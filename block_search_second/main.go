// Lemma 8.6, second program: exhaustion of patches of triangles and squares. Branches over complete fillings of a vertex.
// The solid is a table of dart classes from solids/bicupola_*.txt, written by solids_bicupola.py. Exact integer coordinates.
//
//	go run -C block_search_second . SOLID SEEDS RADIUS NODES [nostate]   a search from every seed; nostate: the state rule is off (control)
//	go run -C block_search_second . SOLID follow TILINGS RADIUS          control: follow the tiling for J36 of Theorem A from each tile
//
// Seed file: a line "seed NAME ASSUMPTIONS", then lines "n a b c d k": the n-gon on the left of the edge from a+bz+cz^2+dz^3 in direction z^k,
// z=exp(pi i/6). Assumptions: AxB no A x B squares in a block, tri3 no triangle with three squares beside it, hex no vertex 3^6.
package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"sort"
	"strconv"
	"strings"
)

type P [4]int16

var zp [12]P

func mulz(p P) P { // z^4 = z^2 - 1
	return P{-p[3], p[0], p[1] + p[3], p[2]}
}
func add(a, b P) P { return P{a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]} }
func sub(a, b P) P { return P{a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3]} }

// |p|^2 < 1, exact: |p|^2 = A + B sqrt3
func short(p P) bool {
	a, b, c, d := int(p[0]), int(p[1]), int(p[2]), int(p[3])
	A := a*a + b*b + c*c + d*d + a*c + b*d - 1
	B := a*b + b*c + c*d
	// A + B sqrt3 < 0 ?
	switch {
	case A >= 0 && B >= 0:
		return false
	case A <= 0 && B <= 0:
		return A != 0 || B != 0
	case A > 0: // B<0
		return A*A < 3*B*B
	default: // A<0, B>0
		return A*A > 3*B*B
	}
}

// The conversions float64(...) round each product before it is added: without them the compiler
// may join a product and a sum into one operation on some processors (arm64, not amd64), which
// changes the last digit, the order of vertices at equal distance, and so the numbers of nodes.
func xy(p P) (float64, float64) {
	s := math.Sqrt(3) / 2
	return float64(p[0]) + float64(s*float64(p[1])) + float64(0.5*float64(p[2])), float64(0.5*float64(p[1])) + float64(s*float64(p[2])) + float64(p[3])
}

// hypot is math.Hypot written out with the same rounding on every processor.
func hypot(p, q float64) float64 {
	p, q = math.Abs(p), math.Abs(q)
	if p < q {
		p, q = q, p
	}
	if p == 0 {
		return 0
	}
	q = q / p
	return float64(p * math.Sqrt(1+float64(q*q)))
}

type Vert struct {
	p   P
	occ uint16
	at  [12]int16 // tile whose corner at this vertex starts in direction d, or -1
}
type Tile struct {
	n, k int8
	v    [4]int16
}

var (
	dsize, dnext, dtw []int
	vs                []Vert
	vi                = map[P]int16{}
	ts                []Tile
	forb              [][2]int
	noTri3, noHex     bool
	nostate           bool
	par               []int32
	ex                []bool
	cx, cy            float64
)

func (t *Tile) turn() int { return 12 / int(t.n) }

// corner sectors
func secmask(d, n int) uint16 {
	w := 2
	if n == 4 {
		w = 3
	}
	var m uint16
	for i := 0; i < w; i++ {
		m |= 1 << uint((d+i)%12)
	}
	return m
}
func dirOf(n, k, j int) int { return (k + j*12/n) % 12 }

func gap1(occ uint16) bool { // a free gap of exactly one sector
	for d := 0; d < 12; d++ {
		if occ>>uint(d)&1 == 0 && occ>>uint((d+1)%12)&1 == 1 && occ>>uint((d+11)%12)&1 == 1 {
			return true
		}
	}
	return false
}

type undo struct{ nv, nt int }

func mark() undo { return undo{len(vs), len(ts)} }
func back(u undo) {
	for len(ts) > u.nt {
		t := ts[len(ts)-1]
		n := int(t.n)
		for j := 0; j < n; j++ {
			v := &vs[t.v[j]]
			d := dirOf(n, int(t.k), j)
			v.occ &^= secmask(d, n)
			v.at[d] = -1
		}
		ts = ts[:len(ts)-1]
	}
	for len(vs) > u.nv {
		delete(vi, vs[len(vs)-1].p)
		vs = vs[:len(vs)-1]
	}
}

// place an n-gon; false (state unchanged) if impossible
func place(n int, p P, k int) bool {
	u := mark()
	var id [4]int16
	q := p
	for j := 0; j < n; j++ {
		d := dirOf(n, k, j)
		i, ok := vi[q]
		if ok {
			if vs[i].occ&secmask(d, n) != 0 {
				back(u)
				return false
			}
		} else {
			for x := range vs {
				if short(sub(vs[x].p, q)) {
					back(u)
					return false
				}
			}
			i = int16(len(vs))
			nv := Vert{p: q}
			for e := range nv.at {
				nv.at[e] = -1
			}
			vs = append(vs, nv)
			vi[q] = i
		}
		id[j] = i
		q = add(q, zp[d])
	}
	ts = append(ts, Tile{int8(n), int8(k), id})
	me := int16(len(ts) - 1)
	for j := 0; j < n; j++ {
		d := dirOf(n, k, j)
		v := &vs[id[j]]
		v.occ |= secmask(d, n)
		v.at[d] = me
	}
	for j := 0; j < n; j++ {
		if gap1(vs[id[j]].occ) {
			back(u)
			return false
		}
	}
	if n == 4 {
		for _, f := range forb {
			if inBlock(me, f[0], f[1]) || (f[0] != f[1] && inBlock(me, f[1], f[0])) {
				back(u)
				return false
			}
		}
	}
	return true
}

// tile over the edge of tile t that has direction d; -1 if none
func across(t int16, d int) int16 {
	T := &ts[t]
	j := ((d - int(T.k) + 12) % 12) / (12 / int(T.n))
	w := T.v[(j+1)%int(T.n)]
	return vs[w].at[(d+6)%12]
}
func sqAcross(t int16, d int) int16 {
	r := across(t, d)
	if r >= 0 && ts[r].n == 4 {
		return r
	}
	return -1
}

// is square t in a full block of a (along direction k) by b squares
func inBlock(t int16, a, b int) bool {
	k := int(ts[t].k)
	E, N, W, S := (k+3)%12, (k+6)%12, (k+9)%12, k // directions of right, top, left, bottom edge
	for x0 := 0; x0 < a; x0++ {
	next:
		for y0 := 0; y0 < b; y0++ {
			c := t
			for i := 0; i < x0; i++ {
				if c = sqAcross(c, W); c < 0 {
					return false
				}
			}
			for i := 0; i < y0; i++ {
				if c = sqAcross(c, S); c < 0 {
					break next
				}
			}
			row := c
			for y := 0; y < b; y++ {
				r := row
				for x := 1; x < a; x++ {
					if r = sqAcross(r, E); r < 0 {
						continue next
					}
				}
				if y < b-1 {
					if row = sqAcross(row, N); row < 0 {
						continue next
					}
				}
			}
			return true
		}
	}
	return false
}

func find(x int32) int32 {
	for par[x] != x {
		par[x] = par[par[x]]
		x = par[x]
	}
	return x
}

func free(v int16, d, n int) bool { return vs[v].occ&secmask((d+24)%12, n) == 0 }

// every tile has a state whose component inside the patch has a roll over an open edge
func statesOK() bool {
	D := len(dsize)
	N := len(ts) * D
	if cap(par) < N {
		par = make([]int32, 2*N)
		ex = make([]bool, 2*N)
	}
	par = par[:N]
	ex = ex[:N]
	for i := range par {
		par[i] = int32(i)
		ex[i] = false
	}
	for ti := range ts {
		T := &ts[ti]
		n := int(T.n)
		for d0 := 0; d0 < D; d0++ {
			if dsize[d0] != n {
				continue
			}
			s := int32(ti*D + d0)
			c := d0
			for j := 0; j < n; j++ {
				tw := dtw[c]
				m := dsize[tw]
				c = dnext[c]
				if m > 4 {
					continue
				}
				d := dirOf(n, int(T.k), j)
				a, b := T.v[j], T.v[(j+1)%n]
				o := vs[b].at[(d+6)%12]
				if o < 0 {
					wd := 2
					if m == 4 {
						wd = 3
					}
					// the m-gon on the other side: corner at b starts in direction d+6, corner at a ends in direction d
					if free(b, d+6, m) && free(a, d-wd, m) {
						r := find(s)
						ex[r] = true
					}
					continue
				}
				O := &ts[o]
				if int(O.n) != m {
					continue
				}
				jj := (((d + 6 - int(O.k)) + 12) % 12) / (12 / m)
				e := tw
				for i := 0; i < (m-jj)%m; i++ {
					e = dnext[e]
				}
				r1, r2 := find(s), find(int32(int(o)*D+e))
				if r1 != r2 {
					par[r1] = r2
					ex[r2] = ex[r2] || ex[r1]
				}
			}
		}
	}
	for ti := range ts {
		ok := false
		for d := 0; d < D && !ok; d++ {
			if dsize[d] == int(ts[ti].n) && ex[find(int32(ti*D+d))] {
				ok = true
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

func shapeOK() bool {
	if noTri3 {
		for i := range ts {
			if ts[i].n == 3 {
				c := 0
				for j := 0; j < 3; j++ {
					if sqAcross(int16(i), dirOf(3, int(ts[i].k), j)) >= 0 {
						c++
					}
				}
				if c == 3 {
					return false
				}
			}
		}
	}
	if noHex {
		for i := range vs {
			if vs[i].occ == 0xfff {
				c := 0
				for d := 0; d < 12; d++ {
					if t := vs[i].at[d]; t >= 0 && ts[t].n == 3 {
						c++
					}
				}
				if c == 6 {
					return false
				}
			}
		}
	}
	return true
}
func patchOK() bool {
	if !shapeOK() {
		return false
	}
	if nostate {
		return true
	}
	if !statesOK() {
		return false
	}
	return true
}

type pl struct {
	n, k int8
	p    P
}

// all complete fillings of vertex v that leave a legal patch
func fillings(v int16, cur []pl, out *[][]pl) {
	occ := vs[v].occ
	if occ == 0xfff {
		if patchOK() {
			*out = append(*out, append([]pl(nil), cur...))
		}
		return
	}
	d := 0
	for !(occ>>uint(d)&1 == 0 && occ>>uint((d+11)%12)&1 == 1) {
		d++
	}
	for _, n := range []int{3, 4} {
		u := mark()
		p := vs[v].p
		if place(n, p, d) {
			fillings(v, append(cur, pl{int8(n), int8(d), p}), out)
			back(u)
		}
	}
}

type cand struct {
	v int16
	r float64
}

func dist(v int16) float64 {
	x, y := xy(vs[v].p)
	return hypot(x-cx, y-cy)
}

const LOOK = 14

// next vertex: the one with fewest fillings among the LOOK nearest open vertices within the radius
func choose(R float64) (int16, [][]pl) {
	var cs []cand
	for i := range vs {
		if vs[i].occ != 0xfff {
			if r := dist(int16(i)); r <= R {
				cs = append(cs, cand{int16(i), r})
			}
		}
	}
	if len(cs) == 0 {
		return -1, nil
	}
	sort.Slice(cs, func(a, b int) bool {
		if cs[a].r != cs[b].r {
			return cs[a].r < cs[b].r
		}
		return cs[a].v < cs[b].v
	})
	if len(cs) > LOOK {
		cs = cs[:LOOK]
	}
	best := int16(-1)
	var bf [][]pl
	for _, c := range cs {
		var f [][]pl
		fillings(c.v, nil, &f)
		if best < 0 || len(f) < len(bf) {
			best, bf = c.v, f
		}
		if len(f) <= 1 {
			break
		}
	}
	return best, bf
}

var nodes, maxnodes int
var maxr float64
var surv bool

func search(R float64) bool { // true: stop
	nodes++
	if nodes > maxnodes {
		return true
	}
	v, f := choose(R)
	if v < 0 {
		surv = true
		return true
	}
	if r := dist(v); r > maxr {
		maxr = r
	}
	for _, c := range f {
		u := mark()
		for _, q := range c {
			if !place(int(q.n), q.p, int(q.k)) {
				panic("replay")
			}
		}
		if search(R) {
			return true
		}
		back(u)
	}
	return false
}

type raw struct {
	n int
	p P
	k int
}

type seed struct {
	name  string
	opt   []string
	tiles []raw
}

func readSeeds(fn string) (L []seed) {
	f, e := os.Open(fn)
	if e != nil {
		panic(e)
	}
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		w := strings.Fields(sc.Text())
		if len(w) == 0 {
			continue
		}
		if w[0] == "seed" {
			L = append(L, seed{w[1], w[2:], nil})
			continue
		}
		var x [6]int
		for i := range x {
			x[i], e = strconv.Atoi(w[i])
			if e != nil {
				panic(e)
			}
		}
		k := len(L) - 1
		L[k].tiles = append(L[k].tiles, raw{x[0], P{int16(x[1]), int16(x[2]), int16(x[3]), int16(x[4])}, x[5]})
	}
	return
}

func assume(opt []string) {
	forb, noTri3, noHex = nil, false, false
	for _, w := range opt {
		switch w {
		case "tri3":
			noTri3 = true
		case "hex":
			noHex = true
		default:
			var a, b int
			if k, _ := fmt.Sscanf(w, "%dx%d", &a, &b); k != 2 {
				panic(w)
			}
			forb = append(forb, [2]int{a, b})
		}
	}
}

func canon(n int, p P, k int) string { // smallest starting vertex
	best := ""
	q := p
	for j := 0; j < n; j++ {
		d := dirOf(n, k, j)
		s := fmt.Sprint(n, q, d)
		if best == "" || s < best {
			best = s
		}
		q = add(q, zp[d])
	}
	return best
}

func reset() {
	vs = vs[:0]
	ts = ts[:0]
	vi = map[P]int16{}
}

func center() {
	cx, cy = 0, 0
	for i := range vs {
		x, y := xy(vs[i].p)
		cx += x / float64(len(vs))
		cy += y / float64(len(vs))
	}
}

// follow the tiling for J36: at the vertex chosen by the search take the filling that belongs to the tiling
func follow(fn string, R float64) {
	b, e := os.ReadFile(fn)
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
			var t raw
			fmt.Sscanf(x, "%d:%d,%d,%d,%d:%d", &t.n, &t.p[0], &t.p[1], &t.p[2], &t.p[3], &t.k)
			T = append(T, t)
		}
		truth := map[string]bool{}
		for i := -6; i < 7; i++ {
			for j := -6; j < 7; j++ {
				for _, t := range T {
					p := t.p
					for k := range p {
						p[k] += int16(i)*L[0][k] + int16(j)*L[1][k]
					}
					truth[canon(t.n, p, t.k)] = true
				}
			}
		}
		followed, refused := 0, 0
		for _, t := range T {
			reset()
			place(t.n, t.p, t.k)
			center()
			for {
				v, fl := choose(R)
				if v < 0 {
					followed++
					break
				}
				found := false
				for _, c := range fl {
					all := true
					for _, q := range c {
						all = all && truth[canon(int(q.n), q.p, int(q.k))]
					}
					if all {
						found = true
						for _, q := range c {
							place(int(q.n), q.p, int(q.k))
						}
						break
					}
				}
				if !found {
					refused++
					break
				}
			}
		}
		fmt.Printf("tiling for J36: followed to radius %g from %d of %d tiles, right filling refused from %d\n", R, followed, len(T), refused)
	}
}

func main() {
	zp[0] = P{1, 0, 0, 0}
	for i := 1; i < 12; i++ {
		zp[i] = mulz(zp[i-1])
	}
	f, e := os.Open(os.Args[1])
	if e != nil {
		panic(e)
	}
	var D int
	fmt.Fscan(f, &D)
	for i := 0; i < D; i++ {
		var a, b, c int
		fmt.Fscan(f, &a, &b, &c)
		dsize, dnext, dtw = append(dsize, a), append(dnext, b), append(dtw, c)
	}
	fmt.Println("#", strings.Join(os.Args[1:], " "))
	if os.Args[2] == "follow" {
		R, _ := strconv.ParseFloat(os.Args[4], 64)
		follow(os.Args[3], R)
		return
	}
	R, _ := strconv.ParseFloat(os.Args[3], 64)
	maxnodes, _ = strconv.Atoi(os.Args[4])
	nostate = len(os.Args) > 5 && os.Args[5] == "nostate"
	all, dead := 0, 0
	for _, s := range readSeeds(os.Args[2]) {
		reset()
		assume(s.opt)
		all++
		ok := true
		for _, r := range s.tiles {
			ok = ok && place(r.n, r.p, r.k)
		}
		if !ok {
			fmt.Println(s.name, "SEED REFUSED")
			continue
		}
		center()
		nodes, maxr, surv = 0, 0, false
		if patchOK() {
			search(R)
		}
		res := "NO PATCH LEFT"
		if surv {
			res = "PATCH LEFT"
		} else if nodes > maxnodes {
			res = "NODE BOUND"
		} else {
			dead++
		}
		fmt.Printf("%s: %s, nodes %d, radius %.2f, assumptions: %s\n", s.name, res, nodes, maxr, strings.Join(s.opt, " "))
	}
	fmt.Printf("%d searches, without a patch left %d\n", all, dead)
}
