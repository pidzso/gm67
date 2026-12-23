// Propositions 4.2 and 4.3, Lemma 5.2, second program: orientation graph, row words, exhaustion of patches. Exact integer coordinates in Z[zeta_12].
// usage: go run -C seed_search_second . patch SOLID,... SHAPES SEED RADIUS NODES      seeds: 33434 33344 36 44 6
//
//	go run -C seed_search_second . rows SOLID,... 3,4 LENGTH
package main

import (
	"encoding/json"
	"fmt"
	"math"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"
)

type Solid struct {
	F  [][][2]int
	nm string
	// for the chosen shapes:
	nN  int       // nodes = 12*faces
	nxt [][12]int // node, direction e (0..11) of the tile edge -> next node or -1
	lab []int     // label (component) or -1
	nL  int
	use [13]bool
}

func load(nm string, shapes []int) *Solid {
	b, _ := os.ReadFile("../solids/solids_second.json")
	m := map[string][][][2]int{}
	json.Unmarshal(b, &m)
	F, ok := m[nm]
	if !ok {
		panic("no solid " + nm)
	}
	s := &Solid{F: F, nm: nm}
	has := map[int]bool{}
	for _, f := range F {
		has[len(f)] = true
	}
	for _, n := range shapes {
		if has[n] {
			s.use[n] = true
		}
	}
	s.nN = 12 * len(F)
	s.nxt = make([][12]int, s.nN)
	s.lab = make([]int, s.nN)
	for i := range s.nxt {
		s.lab[i] = -1
		for e := range s.nxt[i] {
			s.nxt[i][e] = -1
		}
	}
	for f := range F {
		n := len(F[f])
		if n > 12 || !s.use[n] {
			continue
		}
		for d := 0; d < 12; d++ {
			for j := 0; j < n; j++ {
				e := (d + j*12/n) % 12
				g, k := F[f][j][0], F[f][j][1]
				m := len(F[g])
				if m > 12 || !s.use[m] {
					continue
				}
				s.nxt[12*f+d][e] = 12*g + ((e+6-k*12/m)%12+24)%12
			}
		}
	}
	for v := range s.lab {
		if s.lab[v] >= 0 || !s.use[min(12, len(F[v/12]))] || len(F[v/12]) > 12 {
			continue
		}
		s.lab[v] = s.nL
		st := []int{v}
		for len(st) > 0 {
			x := st[len(st)-1]
			st = st[:len(st)-1]
			for _, y := range s.nxt[x] {
				if y >= 0 && s.lab[y] < 0 {
					s.lab[y] = s.nL
					st = append(st, y)
				}
			}
		}
		s.nL++
	}
	return s
}
func (s *Solid) n(v int) int { return len(s.F[v/12]) }

// labels that contain all used shapes
func (s *Solid) full() []bool {
	c := make([][13]bool, s.nL)
	for v, l := range s.lab {
		if l >= 0 {
			c[l][s.n(v)] = true
		}
	}
	r := make([]bool, s.nL)
	for l := range r {
		r[l] = true
		for n, u := range s.use {
			if u && !c[l][n] {
				r[l] = false
			}
		}
	}
	return r
}
func orient(s *Solid) {
	full := s.full()
	cl := map[string]int{}
	for l := 0; l < s.nL; l++ {
		if !full[l] {
			continue
		}
		var c [2]bool
		for v, k := range s.lab {
			if k == l && s.n(v) == 3 {
				c[v%12%2] = true
			}
		}
		cl[fmt.Sprintf("triangle classes %d", b2i(c[0])+b2i(c[1]))]++
	}
	fmt.Println(s.nm, "labels", s.nL, "with all shapes:", cl)
}
func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

// ---------- rows, escape test in the strip modulo translation
type tk struct{ row, kind int } // kind 0 S, 1 U, 2 D
var baseDir = [3]int{0, 0, 2}
var sizeK = [3]int{4, 3, 3}

func rowNb(w []int, r, kind, e int) (int, int, bool) { // neighbour across the edge with direction e; ok=false: outside
	switch {
	case kind == 0 && (e == 3 || e == 9):
		return r, 0, true
	case kind == 1 && (e == 4 || e == 8):
		return r, 2, true
	case kind == 2 && (e == 2 || e == 10):
		return r, 1, true
	case e == 0: // bottom edge
		if r == 0 {
			return 0, 0, false
		}
		return r - 1, []int{0, 2}[w[r-1]], true
	case e == 6:
		if r == len(w)-1 {
			return 0, 0, false
		}
		return r + 1, []int{0, 1}[w[r+1]], true
	}
	panic("edge")
}
func (s *Solid) rowOK(w []int, l int) bool { // every tile has an escaping state of label l
	type st struct{ r, k, v int }
	seen := map[st]bool{}
	var q []st
	for r := range w {
		for k := 0; k < 3; k++ {
			if (k == 0) != (w[r] == 0) {
				continue
			}
			for v, x := range s.lab {
				if x != l || s.n(v) != sizeK[k] || (v%12-baseDir[k]+12)%(12/sizeK[k]) != 0 {
					continue
				}
				for i := 0; i < sizeK[k]; i++ {
					e := (baseDir[k] + i*12/sizeK[k]) % 12
					if _, _, ok := rowNb(w, r, k, e); !ok && s.nxt[v][e] >= 0 && s.n(s.nxt[v][e]) <= 4 {
						if !seen[st{r, k, v}] {
							seen[st{r, k, v}] = true
							q = append(q, st{r, k, v})
						}
					}
				}
			}
		}
	}
	cov := map[tk]bool{}
	for len(q) > 0 {
		x := q[len(q)-1]
		q = q[:len(q)-1]
		cov[tk{x.r, x.k}] = true
		for i := 0; i < sizeK[x.k]; i++ {
			e := (baseDir[x.k] + i*12/sizeK[x.k]) % 12
			r2, k2, ok := rowNb(w, x.r, x.k, e)
			y := s.nxt[x.v][e]
			if ok && y >= 0 && s.n(y) == sizeK[k2] {
				z := st{r2, k2, y}
				if !seen[z] {
					seen[z] = true
					q = append(q, z)
				}
			}
		}
	}
	for r := range w {
		if w[r] == 0 && !cov[tk{r, 0}] || w[r] == 1 && !(cov[tk{r, 1}] && cov[tk{r, 2}]) {
			return false
		}
	}
	return true
}
func rows(s *Solid, N int) {
	full := s.full()
	res := map[string]bool{}
	deep := 0
	for l := 0; l < s.nL; l++ {
		if !full[l] {
			continue
		}
		// words of length n, breadth first
		cur := [][]int{{}}
		for n := 1; n <= N; n++ {
			var nx [][]int
			for _, w := range cur {
				for a := 0; a < 2; a++ {
					z := append(append([]int{}, w...), a)
					if s.rowOK(z, l) {
						nx = append(nx, z)
					}
				}
			}
			cur = nx
			if len(cur) == 0 {
				break
			}
			deep = max(deep, n)
		}
		for _, w := range cur {
			t := ""
			for _, a := range w {
				t += string("ST"[a])
			}
			res[t] = true
		}
	}
	var L []string
	for t := range res {
		if strings.Contains(t, "S") && strings.Contains(t, "T") {
			L = append(L, t)
		}
	}
	sort.Strings(L)
	n := len(L)
	if n > 12 {
		L = L[:12]
	}
	fmt.Println(s.nm, "rows: longest", deep, "of", N, "; mixed words left:", n, L, "; constant left:", res[strings.Repeat("S", N)], res[strings.Repeat("T", N)])
}

// ---------- patches
type V4 [4]int32

func (a V4) add(b V4) V4 { return V4{a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]} }

var U [12]V4

func initU() {
	U[0] = V4{1, 0, 0, 0}
	for k := 1; k < 12; k++ {
		a := U[k-1]
		U[k] = V4{-a[3], a[0], a[1] + a[3], a[2]}
	}
}
func xy(a V4) (float64, float64) {
	var x, y float64
	for i := 0; i < 4; i++ {
		x += float64(a[i]) * math.Cos(float64(i)*math.Pi/6)
		y += float64(a[i]) * math.Sin(float64(i)*math.Pi/6)
	}
	return x, y
}
func lt1(p, q V4) bool { // |p-q|<1 exactly: P+Q sqrt3 < 1
	a, b, c, d := int64(p[0]-q[0]), int64(p[1]-q[1]), int64(p[2]-q[2]), int64(p[3]-q[3])
	P := a*a + b*b + c*c + d*d + a*c + b*d - 1
	Q := a*b + b*c + c*d
	// P+Q r3 <0 ?
	if P <= 0 && Q <= 0 {
		return P < 0 || Q < 0
	}
	if P >= 0 && Q >= 0 {
		return false
	}
	if P < 0 {
		return P*P > 3*Q*Q
	}
	return P*P < 3*Q*Q
}

type Vert struct {
	p    V4
	r    float64
	occ  uint16 // wedges
	tile [12]int16
}
type Tile struct {
	n, d int
	v    [12]int16
}
type Srch struct {
	s       *Solid
	V       []Vert
	T       []Tile
	idx     map[V4]int
	fill    [13]bool
	sz      []int
	cx, cy  float64
	nodes   int64
	maxT    int
	maxR    float64
	limR    float64
	limN    int64
	surv    int
	byN     [13][12][]int32 // states of an n-gon with base dir: nodes
	dirs    [13][]int
	stamp   [][]int32
	cur     int32
	forced  bool
	survP   string
	stop    bool
	uniqLab map[int]bool
}

func gapOK(occ uint16, fill *[13]bool) bool {
	if occ == 0 || occ == 0xfff {
		return true
	}
	// find an occupied start
	s := bits.TrailingZeros16(occ)
	g := 0
	for k := 1; k <= 12; k++ {
		if occ>>((s+k)%12)&1 == 0 {
			g++
		} else {
			if g > 0 && !fill[g] {
				return false
			}
			g = 0
		}
	}
	return true
}
func inner(n int) int { return 6 - 12/n }

// place tile; returns false (and undoes) when impossible
func (S *Srch) place(n int, p V4, d int) (bool, int) {
	nv0 := len(S.V)
	var vs [12]int16
	st := 12 / n
	in := inner(n)
	q := p
	okk := true
	done := 0
	ti := int16(len(S.T))
	for i := 0; i < n; i++ {
		e := (d + i*st) % 12
		id, ex := S.idx[q]
		if !ex {
			for j := range S.V {
				if lt1(S.V[j].p, q) {
					okk = false
					break
				}
			}
			if !okk {
				break
			}
			x, y := xy(q)
			id = len(S.V)
			S.V = append(S.V, Vert{p: q, r: math.Hypot(x-S.cx, y-S.cy)})
			S.idx[q] = id
		}
		var m uint16
		for k := 0; k < in; k++ {
			m |= 1 << ((e + k) % 12)
		}
		v := &S.V[id]
		if v.occ&m != 0 {
			okk = false
			break
		}
		if !gapOK(v.occ|m, &S.fill) {
			okk = false
			break
		}
		v.occ |= m
		for k := 0; k < in; k++ {
			v.tile[(e+k)%12] = ti
		}
		vs[i] = int16(id)
		done++
		q = q.add(U[e])
	}
	S.T = append(S.T, Tile{n: n, d: d, v: vs})
	if !okk {
		S.unplace(done, nv0)
		return false, 0
	}
	return true, nv0
}
func (S *Srch) unplace(done, nv0 int) {
	t := &S.T[len(S.T)-1]
	for i := 0; i < done; i++ {
		e := (t.d + i*12/t.n) % 12
		for k := 0; k < inner(t.n); k++ {
			S.V[t.v[i]].occ &^= 1 << ((e + k) % 12)
		}
	}
	for j := nv0; j < len(S.V); j++ {
		delete(S.idx, S.V[j].p)
	}
	S.V = S.V[:nv0]
	S.T = S.T[:len(S.T)-1]
}

// wedge clockwise (cw) or counterclockwise free beside direction e
func (S *Srch) room(v int16, e int, cw bool, a int) bool { // can an angle of a units sit directly beside direction e
	occ := S.V[v].occ
	g := 0
	for k := 0; k < 12; k++ {
		x := (e + k) % 12
		if cw {
			x = (e - 1 - k + 24) % 12
		}
		if occ>>x&1 == 1 {
			break
		}
		g++
	}
	return a <= g && S.fill[g-a]
}

type qs struct {
	t int
	v int32
}

func (S *Srch) test(L []bool) ([]bool, bool) {
	s := S.s
	for len(S.stamp) < len(S.T) {
		S.stamp = append(S.stamp, make([]int32, s.nN))
	}
	S.cur++
	c := S.cur
	q := make([]qs, 0, 4096)
	nb := make([][12]int16, len(S.T))
	for t := range S.T {
		T := &S.T[t]
		st := 12 / T.n
		var opn [12]uint16 // sizes possible outside
		for i := 0; i < T.n; i++ {
			e := (T.d + i*st) % 12
			a, b := T.v[i], T.v[(i+1)%T.n]
			// outside at a: wedge e-1 (clockwise side)
			if S.V[a].occ>>((e+11)%12)&1 == 1 {
				nb[t][e] = S.V[a].tile[(e+11)%12]
			} else if S.V[b].occ>>((e+6)%12)&1 == 1 {
				nb[t][e] = S.V[b].tile[(e+6)%12]
			} else {
				nb[t][e] = -1
				for _, m := range S.sz {
					if S.room(a, e, true, inner(m)) && S.room(b, (e+6)%12, false, inner(m)) {
						opn[e] |= 1 << m
					}
				}
			}
		}
		for i := 0; i < T.n; i++ {
			e := (T.d + i*st) % 12
			if nb[t][e] >= 0 {
				continue
			}
			for _, v := range S.byN[T.n][T.d] {
				if !L[s.lab[v]] || S.stamp[t][v] == c {
					continue
				}
				y := s.nxt[v][e]
				if y >= 0 && opn[e]>>s.n(y)&1 == 1 {
					S.stamp[t][v] = c
					q = append(q, qs{t, v})
				}
			}
		}
	}
	for len(q) > 0 {
		x := q[len(q)-1]
		q = q[:len(q)-1]
		T := &S.T[x.t]
		for _, e := range S.dirs[T.n] {
			e = (e + T.d) % 12
			u := nb[x.t][e]
			if u < 0 {
				continue
			}
			y := s.nxt[x.v][e]
			if y < 0 || s.n(y) != S.T[u].n || S.stamp[u][y] == c {
				continue
			}
			S.stamp[u][y] = c
			q = append(q, qs{int(u), int32(y)})
		}
	}
	out := append([]bool{}, L...)
	h := make([]bool, len(L))
	for t := range S.T {
		T := &S.T[t]
		for i := range h {
			h[i] = false
		}
		for _, v := range S.byN[T.n][T.d] {
			if S.stamp[t][v] == c {
				h[s.lab[v]] = true
			}
		}
		any := false
		for i := range h {
			out[i] = out[i] && h[i]
			any = any || out[i]
		}
		if !any {
			return nil, false
		}
	}
	return out, true
}
func (S *Srch) rec(L []bool) {
	if S.stop {
		return
	}
	S.nodes++
	if S.nodes >= S.limN {
		S.stop = true
		return
	}
	L, ok := S.test(L)
	if !ok {
		return
	}
	S.maxT = max(S.maxT, len(S.T))
	best := -1
	for i := range S.V {
		if S.V[i].occ != 0xfff && (best < 0 || S.V[i].r < S.V[best].r-1e-7) {
			best = i
		}
	}
	S.maxR = max(S.maxR, S.V[best].r)
	if S.V[best].r > S.limR {
		S.surv++
		if S.surv == 1 {
			var sb strings.Builder
			for _, t := range S.T {
				p := S.V[t.v[0]].p
				fmt.Fprintf(&sb, "%d:%d,%d,%d,%d:%d ", t.n, p[0], p[1], p[2], p[3], t.d)
			}
			S.survP = sb.String()
			S.stop = true
		}
		return
	}
	v := S.V[best]
	// first empty wedge after an occupied one
	d := 0
	for !(v.occ>>d&1 == 0 && v.occ>>((d+11)%12)&1 == 1) {
		d++
	}
	for _, n := range S.sz {
		ok, nv := S.place(n, v.p, d)
		if ok {
			S.rec(L)
			S.unplace(n, nv)
		}
	}
}
func newS(s *Solid) *Srch {
	S := &Srch{s: s, idx: map[V4]int{}}
	S.fill[0] = true
	for n, u := range s.use {
		if u {
			S.sz = append(S.sz, n)
			for i := 0; i < n; i++ {
				S.dirs[n] = append(S.dirs[n], i*12/n)
			}
		}
	}
	for g := 1; g < 13; g++ {
		for _, n := range S.sz {
			if g >= inner(n) && S.fill[g-inner(n)] {
				S.fill[g] = true
			}
		}
	}
	for v, l := range s.lab {
		if l < 0 {
			continue
		}
		n := s.n(v)
		for d := 0; d < 12; d++ {
			if (v%12-d+12)%(12/n) == 0 {
				S.byN[n][d] = append(S.byN[n][d], int32(v))
			}
		}
	}
	return S
}
func patch(s *Solid, seed string, limR float64, limN int64) {
	S := newS(s)
	S.limR, S.limN = limR, limN
	t0 := time.Now()
	put := func(n, d int) {
		if ok, _ := S.place(n, V4{}, d); !ok {
			panic("seed")
		}
	}
	switch seed {
	case "33434":
		put(3, 0)
		put(3, 2)
		put(4, 4)
		put(3, 7)
		put(4, 9)
	case "33344":
		put(3, 0)
		put(3, 2)
		put(3, 4)
		put(4, 6)
		put(4, 9)
	case "36":
		for i := 0; i < 6; i++ {
			put(3, 2*i)
		}
	case "44":
		for i := 0; i < 4; i++ {
			put(4, 3*i)
		}
	case "6":
		S.cx, S.cy = 0.5, math.Sqrt(3)/2
		put(6, 0)
	default:
		panic("seed name")
	}
	S.rec(s.full())
	r := "DEAD (tree finished)"
	if S.surv > 0 {
		r = "SURVIVES to radius"
	} else if S.stop {
		r = "node limit"
	}
	fmt.Printf("%s shapes %v seed %s: %s; nodes %d, largest patch %d tiles, radius %.2f, %.1fs\n", s.nm, S.sz, seed, r, S.nodes, S.maxT, S.maxR, time.Since(t0).Seconds())
	if S.survP != "" && len(os.Args) > 7 {
		fmt.Println("PATCH", S.survP)
	}
}
func main() {
	initU()
	mode := os.Args[1]
	var sh []int
	for _, x := range strings.Split(os.Args[3], ",") {
		k, _ := strconv.Atoi(x)
		sh = append(sh, k)
	}
	for _, nm := range strings.Split(os.Args[2], ",") {
		s := load(nm, sh)
		switch mode {
		case "orient":
			orient(s)
		case "rows":
			N, _ := strconv.Atoi(os.Args[4])
			rows(s, N)
		case "patch":
			R, _ := strconv.ParseFloat(os.Args[5], 64)
			N, _ := strconv.ParseInt(os.Args[6], 10, 64)
			patch(s, os.Args[4], R, N)
		}
	}
}
