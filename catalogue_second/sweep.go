package main

import (
	"encoding/json"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
)

func netSolid(name string, N [][]int) *Solid {
	// neighbour lists of the source
	S := &Solid{name: name}
	for f, l := range N {
		S.n = append(S.n, len(l))
		var r [][2]int
		for _, g := range l {
			at := -1
			for k, x := range N[g] {
				if x == f {
					at = k
				}
			}
			r = append(r, [2]int{g, at})
		}
		S.ac = append(S.ac, r)
	}
	return S
}

// Tab is the file source_second.json written by source_data.py
type Tab struct {
	Names   map[string]string  // name in the source -> name in solids_combinatorial.json
	Nets    map[string][][]int // neighbour lists of the source
	Tilings []NT
}

func loadTab(dir string) Tab {
	var t Tab
	b, _ := os.ReadFile(dir + "/source_second.json")
	if e := json.Unmarshal(b, &t); e != nil {
		panic(e)
	}
	return t
}
func atoi(s string) int {
	v, e := strconv.Atoi(s)
	if e != nil {
		panic(e)
	}
	return v
}

type agg struct {
	compat, plane, hollow, band, bounded int
	k0                                   int
	first                                string
	num, den                             int64
	where                                string
}

func compatible(S *Solid, T *Torus) bool {
	for _, n := range T.n {
		ok := false
		for _, m := range S.n {
			if m == n {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// tables: every solid of the source on every tiling of the source; solids that solids_combinatorial.json contains are taken from there
func tables(tab Tab) {
	S := loadSolids("../solids/solids_combinatorial.json")
	var T []*Torus
	for _, x := range tab.Tilings {
		t, e := fromAuthors(x.Name, x.D)
		if e != nil {
			panic(e)
		}
		T = append(T, t)
	}
	var names []string
	for n := range tab.Nets {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		s, own := S[tab.Names[n]]
		if !own {
			s = netSolid(n, tab.Nets[n])
		}
		var c [4]int
		var pl []string
		for i, t := range T {
			r := roll(s, t)
			k := r.rank
			if r.plane {
				k = 3
				pl = append(pl, tab.Tilings[i].Name)
			}
			c[k]++
		}
		fmt.Printf("solid\t%s\tnone/bounded=%d\tband=%d\thollow=%d\tplane=%d\t%s\n", n, c[0], c[1], c[2], c[3], strings.Join(pl, " | "))
	}
}

// sweep: the 87 solids of Table 1 on the catalogue tilings; only the names are read from table1_faces.txt
func sweep(k0, k1 int) {
	S := loadSolids("../solids/solids_combinatorial.json")
	b, e := os.ReadFile("../solids/table1_faces.txt")
	if e != nil {
		panic(e)
	}
	sol := map[string]*Solid{}
	var names []string
	for _, l := range strings.Split(string(b), "\n") {
		w := strings.Fields(l)
		if len(w) == 3 && w[0] == "solid" {
			n := w[1]
			s, ok := S[n]
			if !ok && strings.HasSuffix(n, "_mirror") {
				s, ok = S[strings.TrimSuffix(n, "_mirror")+"_R"]
			} else if !ok {
				s, ok = S[n+"_L"]
			}
			if !ok {
				panic("no solid " + n)
			}
			sol[n] = s
			names = append(names, n)
		}
	}
	A := map[string]*agg{}
	for _, n := range names {
		A[n] = &agg{den: 1}
	}
	var mu sync.Mutex
	for k := k0; k <= k1; k++ {
		fs := files(k)
		ch := make(chan string)
		var wg sync.WaitGroup
		nt := 0
		for w := 0; w < 2; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for f := range ch {
					T, e := loadTes(f)
					if e != nil {
						fmt.Println("FAIL", rel(f), e)
						continue
					}
					mu.Lock()
					nt++
					mu.Unlock()
					for _, n := range names {
						s := sol[n]
						if !compatible(s, T) {
							continue
						}
						r := roll(s, T)
						mu.Lock()
						g := A[n]
						g.compat++
						switch {
						case r.plane:
							g.plane++
							if g.k0 == 0 || g.k0 == k && T.name < g.first {
								g.k0, g.first = k, T.name
							}
							fmt.Printf("PLANE %s on %s (%d tiles, coverage group %d)\n", n, T.name, len(T.n), r.den/int64(len(T.n)))
						case r.rank == 2:
							g.hollow++
						case r.rank == 1:
							g.band++
						default:
							g.bounded++
						}
						if c := r.num*g.den - g.num*r.den; c > 0 || c == 0 && r.num > 0 && T.name < g.where {
							g.num, g.den, g.where = r.num, r.den, T.name
						}
						mu.Unlock()
					}
				}
			}()
		}
		for _, f := range fs {
			ch <- f
		}
		close(ch)
		wg.Wait()
		fmt.Println("k", k, "tilings", nt)
	}
	for _, n := range names {
		g := A[n]
		fmt.Printf("%-28s compat %5d plane %3d hollow %5d band %5d bounded %5d k0 %d best %.4f (%d/%d) %s\n", n, g.compat, g.plane, g.hollow, g.band, g.bounded, g.k0, float64(g.num)/float64(g.den), g.num, g.den, strings.TrimSuffix(g.where, ".tes"))
	}
}
