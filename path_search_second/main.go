// Lemma 6.3, second program: patch exhaustion for triangle-square tilings with the condition
// "every tile of the patch has a state whose component inside the patch has >= need live exits".
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math"
	"os"
	"strings"
	"time"
)

type Solid struct {
	name             string
	size, nx, pv, tw []int
	leaf             []bool // arriving on this dart: every other edge of the face is blocked
}

func load(fn string) map[string]*Solid {
	f, e := os.Open(fn)
	if e != nil {
		panic(e)
	}
	m := map[string]*Solid{}
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		l := sc.Text()
		i := strings.LastIndex(l, " ")
		var n int
		fmt.Sscan(l[i+1:], &n)
		s := &Solid{name: l[:i]}
		for k := 0; k < n; k++ {
			sc.Scan()
			var a, b, c int
			fmt.Sscan(sc.Text(), &a, &b, &c)
			s.size = append(s.size, a)
			s.nx = append(s.nx, b)
			s.tw = append(s.tw, c)
		}
		s.pv = make([]int, n)
		for a, b := range s.nx {
			s.pv[b] = a
		}
		s.leaf = make([]bool, n)
		for a := range s.nx {
			ok := true
			b := s.nx[a]
			for i := 1; i < s.size[a]; i++ {
				if s.tw[b] >= 0 {
					ok = false
				}
				b = s.nx[b]
			}
			s.leaf[a] = ok
		}
		m[s.name] = s
	}
	return m
}

type P [4]int8

func add(p, q P) P { return P{p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3]} }

var dir [12]P

func init() {
	d := P{1, 0, 0, 0}
	for i := range dir {
		dir[i] = d
		d = P{-d[3], d[0], d[1] + d[3], d[2]}
	}
}
func xy(p P) (float64, float64) {
	s := math.Sqrt(3) / 2
	a, b, c, d := float64(p[0]), float64(p[1]), float64(p[2]), float64(p[3])
	return a + b*s + c/2, b/2 + c*s + d
}

type Tile struct {
	n  int
	v  P
	d  int
	nb [4]int // neighbour tile or -1
	ne [4]int
}
type EK struct {
	p P
	d int8
}
type Search struct {
	s           *Solid
	need        int
	rad         float64
	t           []Tile
	occ         map[P]uint16
	edge        map[EK][2]int // directed edge (left side tile)
	nodes, hit  int64
	maxn        int64
	first       []string
	seedDist    func(x, y float64) float64
	keep        int
	par         []int32
	ex          []int32
	sz          []int32
	pend        int // a component with one exit and at most pend states is accepted (it may hang on the path outside the patch)
	comp2       bool
	minR        float64
	forced      bool
	stopfirst   bool
	ind         int // >0: squares count only in states whose blocked (up) edge is at distance ind from the end of the square region
	bad         []bool
	noiso, no44 bool  // no triangle with three square neighbours; no vertex 4^4
	maxrow      int   // forbid more squares than this in a line (0: no bound)
	req         []int // required states (tile*N+class)
}

func (S *Search) place(n int, v P, d int) bool {
	step := 12 / n
	corner := map[int]int{3: 2, 4: 3}[n]
	var vs [4]P
	p := v
	for i := 0; i < n; i++ {
		vs[i] = p
		dd := (d + i*step) % 12
		var m uint16
		for j := 0; j < corner; j++ {
			m |= 1 << ((dd + j) % 12)
		}
		if S.occ[p]&m != 0 {
			return false
		}
		p = add(p, dir[dd])
	}
	// distance test for new vertices
	for i := 0; i < n; i++ {
		if S.occ[vs[i]] == 0 {
			x, y := xy(vs[i])
			for q, o := range S.occ {
				if o == 0 {
					continue
				}
				a, b := xy(q)
				if (a-x)*(a-x)+(b-y)*(b-y) < 0.999 {
					return false
				}
			}
		}
	}
	T := Tile{n: n, v: v, d: d, nb: [4]int{-1, -1, -1, -1}}
	id := len(S.t)
	S.t = append(S.t, T)
	for i := 0; i < n; i++ {
		dd := (d + i*step) % 12
		for j := 0; j < corner; j++ {
			S.occ[vs[i]] |= 1 << ((dd + j) % 12)
		}
		S.edge[EK{vs[i], int8(dd)}] = [2]int{id, i}
		w := add(vs[i], dir[dd])
		if o, ok := S.edge[EK{w, int8((dd + 6) % 12)}]; ok {
			S.t[id].nb[i] = o[0]
			S.t[id].ne[i] = o[1]
			S.t[o[0]].nb[o[1]] = id
			S.t[o[0]].ne[o[1]] = i
		}
	}
	if S.maxrow > 0 && n == 4 {
		for i := 0; i < 2; i++ {
			c := 1
			for _, e0 := range []int{i, i + 2} {
				a, e := id, e0
				for S.t[a].nb[e] >= 0 && S.t[S.t[a].nb[e]].n == 4 && c <= S.maxrow {
					b := S.t[a].nb[e]
					e = (S.t[a].ne[e] + 2) % 4
					a = b
					c++
				}
			}
			if c > S.maxrow {
				S.unplace()
				return false
			}
		}
	}
	if S.noiso {
		chk := []int{id}
		for i := 0; i < n; i++ {
			if S.t[id].nb[i] >= 0 {
				chk = append(chk, S.t[id].nb[i])
			}
		}
		for _, a := range chk {
			if S.t[a].n == 3 {
				c := 0
				for i := 0; i < 3; i++ {
					if b := S.t[a].nb[i]; b >= 0 && S.t[b].n == 4 {
						c++
					}
				}
				if c == 3 {
					S.unplace()
					return false
				}
			}
		}
	}
	if S.no44 && n == 4 {
		// two squares side by side with a third at a right angle at the common vertex
		for i := 0; i < 4; i++ {
			a, b := S.t[id].nb[i], S.t[id].nb[(i+1)%4]
			if a >= 0 && b >= 0 && S.t[a].n == 4 && S.t[b].n == 4 {
				S.unplace()
				return false
			}
		}
		for i := 0; i < 4; i++ {
			a := S.t[id].nb[i]
			if a >= 0 && S.t[a].n == 4 {
				for _, k := range []int{1, 3} {
					b := S.t[a].nb[(S.t[id].ne[i]+k)%4]
					if b >= 0 && S.t[b].n == 4 {
						S.unplace()
						return false
					}
				}
			}
		}
	}
	// gap test: no free gap of length 1
	for i := 0; i < n; i++ {
		o := S.occ[vs[i]]
		for k := 0; k < 12; k++ {
			if o>>k&1 == 0 && o>>((k+1)%12)&1 == 1 && o>>((k+11)%12)&1 == 1 {
				S.unplace()
				return false
			}
		}
	}
	return true
}
func (S *Search) unplace() {
	id := len(S.t) - 1
	T := S.t[id]
	step := 12 / T.n
	corner := map[int]int{3: 2, 4: 3}[T.n]
	p := T.v
	for i := 0; i < T.n; i++ {
		dd := (T.d + i*step) % 12
		o := S.occ[p]
		for j := 0; j < corner; j++ {
			o &^= 1 << ((dd + j) % 12)
		}
		if o == 0 {
			delete(S.occ, p)
		} else {
			S.occ[p] = o
		}
		delete(S.edge, EK{p, int8(dd)})
		if T.nb[i] >= 0 {
			S.t[T.nb[i]].nb[T.ne[i]] = -1
		}
		p = add(p, dir[dd])
	}
	S.t = S.t[:id]
}
func (S *Search) find(a int32) int32 {
	for S.par[a] != a {
		S.par[a] = S.par[S.par[a]]
		a = S.par[a]
	}
	return a
}

// state = tile*N + dart class sitting on edge 0. Edge i carries nx^i.
func (S *Search) test() bool {
	N := len(S.s.size)
	M := N * len(S.t)
	for len(S.par) < M {
		S.par = append(S.par, 0)
		S.ex = append(S.ex, 0)
		S.sz = append(S.sz, 1)
	}
	for i := 0; i < M; i++ {
		S.par[i] = int32(i)
		S.ex[i] = 0
		S.sz[i] = 1
	}
	for ti := range S.t {
		T := &S.t[ti]
		for c := 0; c < N; c++ {
			if S.s.size[c] != T.n {
				continue
			}
			d := c
			for i := 0; i < T.n; i++ {
				t := S.s.tw[d]
				if t >= 0 {
					if T.nb[i] >= 0 {
						u := T.nb[i]
						if u < ti && S.s.size[t] == S.t[u].n {
							// edge ne carries t; edge 0 carries pv^ne
							e := t
							for k := 0; k < T.ne[i]; k++ {
								e = S.s.pv[e]
							}
							a, b := S.find(int32(ti*N+c)), S.find(int32(u*N+e))
							if a != b {
								S.par[a] = b
								S.ex[b] += S.ex[a]
								S.sz[b] += S.sz[a]
							}
						}
					} else if S.need < 2 || S.pend > 0 || !S.s.leaf[t] {
						S.ex[S.find(int32(ti*N+c))]++
					}
				}
				d = S.s.nx[d]
			}
		}
	}
	if S.ind > 0 {
		for len(S.bad) < M {
			S.bad = append(S.bad, false)
		}
		for i := 0; i < M; i++ {
			S.bad[i] = false
		}
		for ti := range S.t {
			if S.t[ti].n != 4 {
				continue
			}
			for i := 0; i < 4; i++ {
				// index of tile ti in direction i
				a, e, c, open := ti, i, 1, false
				for c <= S.ind {
					b := S.t[a].nb[e]
					if b < 0 {
						open = true
						break
					}
					if S.t[b].n != 4 {
						break
					}
					e = (S.t[a].ne[e] + 2) % 4
					a = b
					c++
				}
				if c == S.ind || (open && c < S.ind) {
					continue
				}
				for cl := 0; cl < N; cl++ {
					if S.s.size[cl] == 4 && S.s.tw[cl] < 0 {
						d := cl // class on edge i is the blocked one; class on edge 0:
						for k := 0; k < i; k++ {
							d = S.s.pv[d]
						}
						S.bad[S.find(int32(ti*N+d))] = true
					}
				}
			}
		}
	}
	for _, r := range S.req {
		if int(S.ex[S.find(int32(r))]) < S.need {
			return false
		}
	}
	for ti := range S.t {
		ok := false
		for c := 0; c < N && !ok; c++ {
			if S.s.size[c] == S.t[ti].n {
				r := S.find(int32(ti*N + c))
				if S.ind > 0 && S.bad[r] {
					continue
				}
				if int(S.ex[r]) >= S.need || (S.ex[r] == 1 && int(S.sz[r]) <= S.pend) {
					ok = true
				}
			}
		}
		if !ok {
			return false
		}
	}
	return true
}
func (S *Search) nearest() (P, float64) {
	best := 1e9
	var bp P
	for p, o := range S.occ {
		if o == 0xfff {
			continue
		}
		x, y := xy(p)
		r := math.Hypot(x, y)
		if r < best-1e-9 || (r < best+1e-9 && lessP(p, bp)) {
			best = r
			bp = p
		}
	}
	return bp, best
}
func lessP(a, b P) bool {
	for i := range a {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}
func (S *Search) dump() string {
	var b strings.Builder
	for _, t := range S.t {
		fmt.Fprintf(&b, "%d:%d,%d,%d,%d:%d ", t.n, t.v[0], t.v[1], t.v[2], t.v[3], t.d)
	}
	return b.String()
}
func (S *Search) rec() bool {
	S.nodes++
	if S.nodes > S.maxn {
		return false
	}
	p, r := S.nearest()
	if r > S.minR {
		S.minR = r
	}
	if r > S.rad {
		S.hit++
		if len(S.first) < S.keep {
			S.first = append(S.first, S.dump())
		}
		return !S.stopfirst
	}
	o := S.occ[p]
	k := 0
	for ; k < 12; k++ {
		if o>>k&1 == 0 && o>>((k+11)%12)&1 == 1 {
			break
		}
	}
	for _, n := range []int{3, 4} {
		if S.place(n, p, k) {
			if S.test() {
				if !S.rec() {
					S.unplace()
					return false
				}
			}
			S.unplace()
		}
	}
	return true
}

func main() {
	solids := flag.String("solids", "j40", "")
	need := flag.Int("need", 2, "")
	rad := flag.Float64("rad", 4, "")
	maxn := flag.Int64("max", 5000000, "")
	keep := flag.Int("keep", 0, "")
	seed := flag.String("seed", "33434", "tiles round the seed vertex")
	file := flag.String("darts", "../solids/dart_table.txt", "")
	out := flag.String("dump", "", "")
	tiles := flag.String("tiles", "", "more seed tiles n:a,b,c,d:k separated by blanks")
	maxrow := flag.Int("maxrow", 0, "")
	pend := flag.Int("pend", 5, "")
	ind := flag.Int("ind", 0, "")
	noiso := flag.Bool("noiso", false, "")
	no44 := flag.Bool("no44", false, "")
	req := flag.String("req", "", "required states tile:class,...; class sits on edge 0 of the tile")
	first := flag.Bool("first", false, "stop at the first survivor")
	flag.Parse()
	m := load(*file)
	for _, n := range strings.Split(*solids, ",") {
		t0 := time.Now()
		S := &Search{s: m[n], need: *need, rad: *rad, maxn: *maxn, keep: *keep, occ: map[P]uint16{}, edge: map[EK][2]int{}, stopfirst: *first}
		S.maxrow = *maxrow
		S.noiso, S.no44 = *noiso, *no44
		S.ind = *ind
		S.pend = *pend
		d := 0
		ok := true
		for _, c := range *seed {
			k := int(c - '0')
			ok = ok && S.place(k, P{}, d%12)
			d += map[int]int{3: 2, 4: 3}[k]
		}
		for _, x := range strings.Fields(*tiles) {
			var k, dd int
			var p P
			fmt.Sscanf(x, "%d:%d,%d,%d,%d:%d", &k, &p[0], &p[1], &p[2], &p[3], &dd)
			if !S.place(k, p, dd) {
				ok = false
				fmt.Println("seed tile refused", x)
			}
		}
		if *req != "" {
			for _, x := range strings.Split(*req, ",") {
				var a, b int
				fmt.Sscanf(x, "%d:%d", &a, &b)
				S.req = append(S.req, a*len(S.s.size)+b)
			}
		}
		if !ok || !S.test() {
			fmt.Println(n, "seed dead")
			continue
		}
		fin := S.rec()
		fmt.Printf("%s ind %d seed %s need %d rad %.2f: finished %v nodes %d survivors %d maxr %.3f time %.1fs\n", n, *ind, *seed, *need, *rad, fin, S.nodes, S.hit, S.minR, time.Since(t0).Seconds())
		if *out != "" {
			f, _ := os.Create(*out)
			for _, l := range S.first {
				fmt.Fprintln(f, l)
			}
			f.Close()
		}
	}
}
