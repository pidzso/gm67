// Lemma 8.6, first program: exhaustion of patches of triangles and squares for J39. Exact integer coordinates in Z[zeta_12].
// Condition: every tile of the patch has a state whose component inside the patch has an exit (a roll over an open edge).
// Branching: over an open edge the next tile is a triangle or a square (two cases, complete). Forced edges first.
// The rolls are those of the function move, written by hand from the description of the solid; block_rolls.py compares them with the solid.
//
//	go run -C block_search_first . -seeds FILE [-solid J36] [-rad R] [-max N]   a search from every seed of the file
//	go run -C block_search_first . -follow TILINGS [-solid J36]                control: follow the tiling for J36 of Theorem A from each tile
//	go run -C block_search_first . -table [-solid J36]                         print the rolls
//
// A line of a seed file is name|assumptions|tiles. Assumptions: AxB no A x B squares in a block, noiso no triangle with three squares
// beside it, nohex no vertex 3^6, centre=x,y the point from which the distances are taken (default: mean of the vertices of the seed).
package main

import (
	"flag"
	"fmt"
	"math"
	"os"
	"sort"
	"strings"
)

type P [4]int16 // a0+a1 z+a2 z^2+a3 z^3, z=exp(pi i/6), z^4=z^2-1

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

// exact: is |p|^2 < 1 ?  |p|^2 = A + B sqrt3 with integers A, B (halves cannot occur here, see norm)
func less1(p P) bool {
	a, b, c, d := int(p[0]), int(p[1]), int(p[2]), int(p[3])
	// |p|^2 = a2+b2+c2+d2 + ac + bd + sqrt3 (ab+bc+cd)
	A := a*a + b*b + c*c + d*d + a*c + b*d - 1
	B := a*b + b*c + c*d
	// A + B sqrt3 < 0 ?
	if A <= 0 && B <= 0 {
		return A < 0 || B < 0
	}
	if A >= 0 && B >= 0 {
		return false
	}
	if A < 0 { // B>0: B sqrt3 < -A
		return 3*B*B < A*A
	}
	return A*A < 3*B*B // A>0,B<0: A < -B sqrt3
}

type Tile struct {
	n      int
	v      [4]P
	d      int
	nb, ne [4]int
}
type EK struct {
	p P
	d int8
}
type S struct {
	t              []Tile
	occ            map[P]uint16
	edge           map[EK][2]int
	kind           string
	nodes          int64
	max            int64
	surv           bool
	maxt           int
	par            []int32
	ex             []int32
	forb           func(s *S, id int) bool
	win, rad, minr float64
	orc            map[EK]int // control: the known tiling
	refused        bool       // the right tile was refused
}

func (s *S) place(n int, v P, d int) bool {
	step := 12 / n
	cor := 3
	if n == 3 {
		cor = 2
	}
	T := Tile{n: n, d: d, nb: [4]int{-1, -1, -1, -1}}
	p := v
	for i := 0; i < n; i++ {
		T.v[i] = p
		dd := (d + i*step) % 12
		var m uint16
		for j := 0; j < cor; j++ {
			m |= 1 << ((dd + j) % 12)
		}
		o := s.occ[p]
		if o&m != 0 {
			return false
		}
		o |= m
		{ // a free sector of 30 degrees cannot be filled
			for k := 0; k < 12; k++ {
				if o>>k&1 == 0 && o>>((k+1)%12)&1 == 1 && o>>((k+11)%12)&1 == 1 {
					return false
				}
			}
		}
		if s.occ[p] == 0 {
			for q := range s.occ {
				if less1(P{q[0] - p[0], q[1] - p[1], q[2] - p[2], q[3] - p[3]}) {
					return false
				}
			}
		}
		p = add(p, dir[dd])
	}
	id := len(s.t)
	s.t = append(s.t, T)
	for i := 0; i < n; i++ {
		dd := (d + i*step) % 12
		for j := 0; j < cor; j++ {
			s.occ[T.v[i]] |= 1 << ((dd + j) % 12)
		}
		s.edge[EK{T.v[i], int8(dd)}] = [2]int{id, i}
		w := add(T.v[i], dir[dd])
		if o, ok := s.edge[EK{w, int8((dd + 6) % 12)}]; ok {
			s.t[id].nb[i], s.t[id].ne[i] = o[0], o[1]
			s.t[o[0]].nb[o[1]], s.t[o[0]].ne[o[1]] = id, i
		}
	}
	return true
}
func (s *S) pop() {
	id := len(s.t) - 1
	T := s.t[id]
	step := 12 / T.n
	cor := 3
	if T.n == 3 {
		cor = 2
	}
	for i := 0; i < T.n; i++ {
		dd := (T.d + i*step) % 12
		o := s.occ[T.v[i]]
		for j := 0; j < cor; j++ {
			o &^= 1 << ((dd + j) % 12)
		}
		if o == 0 {
			delete(s.occ, T.v[i])
		} else {
			s.occ[T.v[i]] = o
		}
		delete(s.edge, EK{T.v[i], int8(dd)})
		if T.nb[i] >= 0 {
			s.t[T.nb[i]].nb[T.ne[i]] = -1
		}
	}
	s.t = s.t[:id]
}

// states of a square: 0..3 E(down side i), 4..7 S(T side i) ; triangle: 0..2 T(down side i), for J36 also 3 A.
// E, T, S are the kinds E, F, S of Section 8; A is the top triangle of J36
// move(kind, n, state, edge): what must be on the other side, seen from its edge e; size 0: no roll
// returns (need size, function edge->state) as (size, base, offset): state = base + (e+offset)%size
func move(kind string, n, st, i int) (int, int, int) {
	if n == 3 && st == 3 { // A: top triangle of J36; over every edge an E with its up side there
		return 4, 0, 2
	}
	if n == 3 { // T(down st)
		switch (i - st + 3) % 3 {
		case 0:
			return 4, 4, 0 // S with T side e
		case 1: // edge ends at the apex; seen from the square it starts there: up = e-1, down = e+1
			return 4, 0, 1
		default:
			return 4, 0, 3
		}
	}
	k := (i - st + 8) % 4
	if st < 4 { // E(down st)
		switch k {
		case 0:
			return 4, 4, 2 // S with E over e, T side opposite
		case 2:
			if kind == "J36" {
				return 3, 3, -1
			}
			return 0, 0, 0
		case 1: // up edge is st+2 = i+1: the common edge ends at up; seen from the triangle it starts at the apex: i = down+2, down = e-2 = e+1
			return 3, 0, 1
		default: // up = i-1: common edge starts at the apex here, ends there for the triangle: e = down+1, down = e-1
			return 3, 0, 2
		}
	}
	switch k { // S(T side st)
	case 0:
		return 3, 0, 0
	case 2:
		return 4, 0, 0 // E with down side e
	case 1: // T side is i-1 : on the neighbour the direction of T side is e+1 ; flipped: e+3
		return 4, 4, 3
	default: // T side = i+1 -> e-1 ; flipped e+1
		return 4, 4, 1
	}
}
func (s *S) find(a int32) int32 {
	for s.par[a] != a {
		s.par[a] = s.par[s.par[a]]
		a = s.par[a]
	}
	return a
}

const N = 12

func (s *S) build() {
	kind := s.kind
	M := N * len(s.t)
	for len(s.par) < M {
		s.par = append(s.par, 0)
		s.ex = append(s.ex, 0)
	}
	for i := 0; i < M; i++ {
		s.par[i], s.ex[i] = int32(i), 0
	}
	for a := range s.t {
		T := &s.t[a]
		ns := T.n
		if ns == 3 && kind == "J36" {
			ns = 4
		} else if ns == 4 {
			ns = 8
		}
		for st := 0; st < ns; st++ {
			for i := 0; i < T.n; i++ {
				sz, ba, of := move(kind, T.n, st, i)
				if sz == 0 {
					continue
				}
				b := T.nb[i]
				if b < 0 {
					s.ex[s.find(int32(a*N+st))]++
					continue
				}
				if s.t[b].n != sz {
					continue
				}
				k := ba
				if of >= 0 {
					k = ba + (T.ne[i]+of)%sz
				}
				x, y := s.find(int32(a*N+st)), s.find(int32(b*N+k))
				if x != y {
					s.par[x] = y
					s.ex[y] += s.ex[x]
				}
			}
		}
	}
}
func (s *S) ns(a int) int {
	if s.t[a].n == 3 {
		if s.kind == "J36" {
			return 4
		}
		return 3
	}
	return 8
}
func (s *S) test() bool {
	s.build()
	for a := range s.t {
		ok := false
		for st := 0; st < s.ns(a) && !ok; st++ {
			ok = s.ex[s.find(int32(a*N+st))] > 0
		}
		if !ok {
			return false
		}
	}
	return true
}
func (s *S) try(a, i, n int) bool { // put an n-gon over edge i of tile a
	T := &s.t[a]
	step := 12 / T.n
	dd := (T.d + i*step) % 12
	w := add(T.v[i], dir[dd])
	if !s.place(n, w, (dd+6)%12) {
		return false
	}
	if s.forb != nil && s.forb(s, len(s.t)-1) || !s.test() {
		s.pop()
		return false
	}
	return true
}

// returns false when stopped (survivor or node bound)
func (s *S) rec(depth int) bool {
	s.nodes++
	if len(s.t) > s.maxt {
		s.maxt = len(s.t)
	}
	if s.nodes > s.max {
		return false
	}
	// lookahead over the open edges near the centre (up to win beyond the nearest one), nearest first; dead or forced edges are used at once
	type oe struct {
		d    float64
		a, i int
	}
	var L []oe
	for a := range s.t {
		for i := 0; i < s.t[a].n; i++ {
			if s.t[a].nb[i] < 0 {
				x, y := xy(s.t[a].v[i])
				x2, y2 := xy(s.t[a].v[(i+1)%s.t[a].n])
				L = append(L, oe{math.Hypot((x+x2)/2-cx, (y+y2)/2-cy), a, i})
			}
		}
	}
	sort.Slice(L, func(i, j int) bool {
		if math.Abs(L[i].d-L[j].d) > 1e-9 {
			return L[i].d < L[j].d
		}
		return L[i].a*4+L[i].i < L[j].a*4+L[j].i
	})
	if L[0].d > s.minr {
		s.minr = L[0].d
	}
	if L[0].d > s.rad {
		s.surv = true
		return false
	}
	ba, bi := L[0].a, L[0].i
	for _, e := range L {
		if e.d > L[0].d+s.win {
			break
		}
		c, w := 0, 0
		if s.orc != nil {
			T := &s.t[e.a]
			dd := (T.d + e.i*12/T.n) % 12
			n := s.orc[EK{add(T.v[e.i], dir[dd]), int8((dd + 6) % 12)}]
			if n == 0 {
				panic("known patch too small")
			}
			if !s.try(e.a, e.i, n) {
				s.refused = true
				return false
			}
			r := s.rec(depth)
			s.pop()
			return r
		}
		for _, n := range []int{3, 4} {
			if s.try(e.a, e.i, n) {
				c++
				w = n
				s.pop()
			}
		}
		if c == 0 {
			return true
		}
		if c == 1 {
			if !s.try(e.a, e.i, w) {
				panic("x")
			}
			r := s.rec(depth)
			s.pop()
			return r
		}
	}
	for _, n := range []int{3, 4} {
		if s.try(ba, bi, n) {
			r := s.rec(depth + 1)
			s.pop()
			if !r {
				return false
			}
		}
	}
	return true
}

var cx, cy float64

func forbidden(F [][2]int, noiso, nohex bool) func(s *S, id int) bool {
	return func(s *S, id int) bool {
		T := &s.t[id]
		if T.n == 4 {
			var r [2]int
			for i := 0; i < 2; i++ {
				r[i] = 1
				for _, e0 := range []int{i, i + 2} {
					a, e := id, e0
					for s.t[a].nb[e] >= 0 && s.t[s.t[a].nb[e]].n == 4 {
						a, e = s.t[a].nb[e], (s.t[a].ne[e]+2)%4
						r[i]++
					}
				}
			}
			if r[0] > r[1] {
				r[0], r[1] = r[1], r[0]
			}
			for _, f := range F {
				if r[0] >= f[0] && r[1] >= f[1] {
					return true
				}
			}
			if noiso {
				for i := 0; i < 4; i++ {
					if b := T.nb[i]; b >= 0 && s.t[b].n == 3 {
						k := 0
						for j := 0; j < 3; j++ {
							if q := s.t[b].nb[j]; q >= 0 && s.t[q].n == 4 {
								k++
							}
						}
						if k == 3 {
							return true
						}
					}
				}
			}
		} else {
			if noiso {
				k := 0
				for j := 0; j < 3; j++ {
					if q := T.nb[j]; q >= 0 && s.t[q].n == 4 {
						k++
					}
				}
				if k == 3 {
					return true
				}
			}
			if nohex {
				for i := 0; i < 3; i++ { // five or more triangles in a row at the vertex T.v[i]
					k := 1
					for _, dr := range []int{0, 1} {
						a, e := id, (i+2*dr)%3 // edges i and i+2 meet in vertex i
						for k < 6 && s.t[a].nb[e] >= 0 && s.t[s.t[a].nb[e]].n == 3 {
							b, g := s.t[a].nb[e], s.t[a].ne[e]
							if dr == 0 {
								g = (g + 1) % 3
							} else {
								g = (g + 2) % 3
							}
							a, e = b, g
							k++
						}
					}
					if k >= 5 {
						return true
					}
				}
			}
		}
		return false
	}
}

type raw struct {
	n int
	p P
	d int
}

func parse(x string) raw { // tile n:a,b,c,d:k
	var t raw
	if k, _ := fmt.Sscanf(x, "%d:%d,%d,%d,%d:%d", &t.n, &t.p[0], &t.p[1], &t.p[2], &t.p[3], &t.d); k != 6 {
		panic(x)
	}
	return t
}

// a new search with the seed placed; false: the seed itself is refused
func start(kind string, tiles []raw, rad float64, max int64) (*S, bool) {
	s := &S{kind: kind, occ: map[P]uint16{}, edge: map[EK][2]int{}, max: max, rad: rad, win: 2}
	c := 0.0
	cx, cy = 0, 0
	for _, t := range tiles {
		if !s.place(t.n, t.p, t.d) {
			return s, false
		}
		for i := 0; i < t.n; i++ {
			a, b := xy(s.t[len(s.t)-1].v[i])
			cx += a
			cy += b
			c++
		}
	}
	cx /= c
	cy /= c
	return s, true
}

func searches(kind, file string, rad float64, max int64) {
	b, e := os.ReadFile(file)
	if e != nil {
		panic(e)
	}
	all, dead := 0, 0
	for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
		f := strings.Split(l, "|")
		var tiles []raw
		for _, x := range strings.Fields(f[2]) {
			tiles = append(tiles, parse(x))
		}
		s, ok := start(kind, tiles, rad, max)
		var F [][2]int
		noiso, nohex := false, false
		for _, x := range strings.Fields(f[1]) {
			var a, b int
			if x == "noiso" {
				noiso = true
			} else if x == "nohex" {
				nohex = true
			} else if strings.HasPrefix(x, "centre=") {
				fmt.Sscanf(x, "centre=%f,%f", &cx, &cy)
			} else if k, _ := fmt.Sscanf(x, "%dx%d", &a, &b); k == 2 {
				F = append(F, [2]int{a, b})
			} else {
				panic(x)
			}
		}
		s.forb = forbidden(F, noiso, nohex)
		all++
		if !ok || !s.test() {
			fmt.Printf("%s: SEED REFUSED\n", f[0])
			continue
		}
		s.rec(0)
		v := "NO PATCH LEFT"
		if s.surv {
			v = "PATCH LEFT"
		} else if s.nodes > s.max {
			v = "NODE BOUND"
		} else {
			dead++
		}
		fmt.Printf("%s: %s, nodes %d, largest patch %d tiles, radius %.2f, assumptions: %s\n", f[0], v, s.nodes, s.maxt, s.minr, f[1])
	}
	fmt.Printf("rolls of %s: %d searches, without a patch left %d\n", kind, all, dead)
}

func follow(kind, file string, rad float64, max int64) {
	b, e := os.ReadFile(file)
	if e != nil {
		panic(e)
	}
	for _, l := range strings.Split(string(b), "\n") {
		w := strings.Fields(l)
		if len(w) < 11 || w[0] != "J36" || w[1] != "LAT" {
			continue
		}
		var L [2]P
		for i := 0; i < 8; i++ {
			fmt.Sscan(w[2+i], &L[i/4][i%4])
		}
		var T []raw
		for _, x := range w[11:] {
			T = append(T, parse(x))
		}
		orc := map[EK]int{}
		for i := -9; i < 10; i++ {
			for j := -9; j < 10; j++ {
				for _, t := range T {
					p := t.p
					for k := range p {
						p[k] += int16(i)*L[0][k] + int16(j)*L[1][k]
					}
					for k := 0; k < t.n; k++ {
						dd := (t.d + k*12/t.n) % 12
						orc[EK{p, int8(dd)}] = t.n
						p = add(p, dir[dd])
					}
				}
			}
		}
		followed, refused := 0, 0
		for _, t := range T {
			s, ok := start(kind, []raw{t}, rad, max)
			s.orc = orc
			if !ok || !s.test() {
				refused++
				continue
			}
			s.rec(0)
			if s.surv {
				followed++
			}
			if s.refused {
				refused++
			}
		}
		fmt.Printf("tiling for J36, rolls of %s: followed to radius %g from %d of %d tiles, right tile refused from %d\n", kind, rad, followed, len(T), refused)
	}
}

func main() {
	kind := flag.String("solid", "J39", "J39 or J36")
	seeds := flag.String("seeds", "", "seed file")
	tilings := flag.String("follow", "", "file with the tilings of Theorem A")
	max := flag.Int64("max", 200000, "bound on the number of patches")
	rad := flag.Float64("rad", 12, "a patch whose open edges are all farther from the centre than rad is left")
	table := flag.Bool("table", false, "print the roll table")
	flag.Parse()
	if *kind != "J39" && *kind != "J36" {
		panic(*kind)
	}
	switch {
	case *table:
		for _, q := range [][2]int{{3, 4}, {4, 8}} {
			for st := 0; st < q[1]; st++ {
				if q[0] == 3 && st == 3 && *kind != "J36" {
					continue
				}
				for i := 0; i < q[0]; i++ {
					sz, ba, of := move(*kind, q[0], st, i)
					fmt.Println(q[0], st, i, sz, ba, of)
				}
			}
		}
	case *tilings != "":
		follow(*kind, *tilings, *rad, *max)
	default:
		searches(*kind, *seeds, *rad, *max)
	}
}
