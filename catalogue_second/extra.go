package main

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

var cat string

func files(k int) []string {
	var r []string
	filepath.Walk(fmt.Sprintf("%s/%02d", cat, k), func(p string, i os.FileInfo, e error) error {
		if e == nil && strings.HasSuffix(p, ".tes") {
			r = append(r, filepath.ToSlash(p))
		}
		return nil
	})
	sort.Strings(r)
	return r
}
func loadTes(p string) (*Torus, error) {
	G, e := parseTes(p)
	if e != nil {
		return nil, e
	}
	return G.develop(strings.TrimPrefix(p, cat+"/"))
}
func rel(p string) string { return strings.TrimPrefix(p, cat+"/") }

// tiling of the source: tile -> list of (tile, pairing id), clockwise
func fromAuthors(name string, d [][][2]int) (*Torus, error) {
	G := &Glue{}
	for _, l := range d {
		G.n = append(G.n, len(l))
	}
	T := &Torus{name: name, n: G.n, pos: make([]Z, len(d)), dir: make([]int, len(d))}
	find := func(u, k, v int) int {
		self := -1
		for pass := 0; pass < 2; pass++ {
			w := -k
			if pass == 1 {
				w = k
			}
			c, at := 0, -1
			for i, x := range d[v] {
				if x[0] == u && x[1] == w {
					c++
					at = i
				}
			}
			if c == 1 {
				if u == v && w == k && k != 0 {
					self = at
					continue
				}
				return at
			}
		}
		return self
	}
	seen := make([]bool, len(d))
	seen[0] = true
	q := []int{0}
	for h := 0; h < len(q); h++ {
		t := q[h]
		n := T.n[t]
		// clockwise list index i is counterclockwise slot -i
		for i := 0; i < n; i++ {
			j := (n - i) % n
			v, k := d[t][i][0], d[t][i][1]
			i2 := find(t, k, v)
			if i2 < 0 {
				return nil, fmt.Errorf("pairing %d %d", t, i)
			}
			n2 := len(d[v])
			j2 := (n2 - i2) % n2
			p, dd := T.vert(t, j)
			qv := p.add(U[dd])
			d2 := (dd + 12) % 24
			for s := 0; s < j2; s++ {
				d2 = (d2 - 24/n2 + 24) % 24
				qv = qv.sub(U[d2])
			}
			if !seen[v] {
				seen[v] = true
				T.pos[v], T.dir[v] = qv, d2
				q = append(q, v)
			} else {
				if T.dir[v] != d2 {
					return nil, fmt.Errorf("direction %d %d", t, i)
				}
				if w := qv.sub(T.pos[v]); w != (Z{}) {
					T.L.insert(w)
				}
			}
		}
	}
	if e := T.verify(); e != "" {
		return T, fmt.Errorf("%s", e)
	}
	return T, nil
}

type NT struct {
	Name string
	D    [][][2]int
}

func extra(a []string) {
	switch a[0] {
	case "build":
		for k := atoi(a[2]); k <= atoi(a[3]); k++ {
			fs := files(k)
			seen := map[string]string{}
			ok, dup, badk := 0, 0, 0
			for _, f := range fs {
				T, e := loadTes(f)
				if e != nil {
					fmt.Println("  FAIL", rel(f), e)
					continue
				}
				c, o, _ := T.canon()
				if o != k {
					badk++
				}
				if g, y := seen[c]; y {
					dup++
					fmt.Println("  dup", rel(f), rel(g))
				}
				seen[c] = f
				ok++
			}
			fmt.Printf("k=%d files %d valid %d duplicates %d wrong-k %d\n", k, len(fs), ok, dup, badk)
		}
	case "source":
		tab := loadTab(a[2])
		L := tab.Tilings
		ca := map[string]string{}
		for k := 1; k <= 4; k++ {
			for _, f := range files(k) {
				T, e := loadTes(f)
				if e != nil {
					fmt.Println("catalogue FAIL", rel(f), e)
					continue
				}
				c, _, _ := T.canon()
				ca[c] = T.name
			}
		}
		used := map[string]string{}
		cnt := map[string]int{}
		for _, x := range L {
			T, e := fromAuthors(x.Name, x.D)
			if e != nil {
				fmt.Println("source tiling FAIL", x.Name, e)
				continue
			}
			c, o, _ := T.canon()
			cnt[x.Name[:1]]++
			if g, y := used[c]; y {
				fmt.Println("SAME TILING TWICE:", x.Name, "=", g, " catalogue:", ca[c], vtypes(T))
			}
			used[c] = x.Name
			if _, y := ca[c]; !y {
				fmt.Println("not in catalogue", x.Name)
			}
			if fmt.Sprint(o) != x.Name[:1] {
				fmt.Println("orbits", o, x.Name)
			}
		}
		fmt.Println("# tilings of the source per k:", cnt, "different tilings:", len(used))
		for c, f := range ca {
			if _, y := used[c]; !y {
				if f[:2] != "04" {
					fmt.Println("# catalogue tiling with k <= 3 that is absent:", f)
				}
			}
		}
		tables(tab)
	}
}
