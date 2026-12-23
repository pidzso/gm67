// Proposition 4.3 and Lemma 5.2: exhaustive patch search. Is there an edge-to-edge tiling by the given shapes, containing the given seed, in which every tile
// lies in the area of one component of a solid P? Necessary condition tested on every patch (optimistic about unknown tiles):
// there is a label k (component of the abstract orientation graph, orientation coset) such that every tile of the patch has a
// state with label k whose component inside the patch can leave the patch over an edge with no tile yet.
// Exhaustion proves: no plane roller on any tiling containing the seed. Exact integer geometry in Z[zeta_12]; floats only choose
// the growth order and test vertex distance < 1 (rejects only if distance < 0.99; the values are discrete and >= 1 or <= 0.52).
// usage: go run -C seed_search_first . SOLIDS.json "solid,solid,..." shapes(e.g. 34) seed maxR maxNodes [dump]
// seeds: v33434, v3464, v3446, h (hexagon), v3366 ..., i.e. any cyclic vertex type written as shapes
package main

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
	"strconv"
	"strings"
)

type P4 [4]int16

var unit [12]P4
var ux, uy [12]float64

type Solid struct {
	Size []int      `json:"size"`
	Adj  [][][2]int `json:"adj"`
}

func add(a, b P4) P4 { return P4{a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]} }

type mvT struct{ res, idx int16 } // target list index within stand[size][residue]
type standT struct {
	n    int
	fd   [][2]int
	lab  []int
	roll [][]int32 // roll[e][state]: -1 not usable, else code g*12+d2 ; e = edge number i of the tile (ccw direction k0+i*12/n, k0=residue)
}

var stand map[[2]int]*standT
var pos map[[3]int]int // (f,d) -> position in its list (unique list since residue determined)
var nlab int

type tile struct {
	n, k int // first edge direction (ccw)
	off  int // state offset
	st   *standT
	v    [12]int32
}
type esc struct{}

type engine struct {
	shapes   []int
	vpos     []P4
	fx, fy   []float64
	occ      []uint16
	vidx     map[P4]int32
	left     [][12]int32 // tile id with directed edge (v,k), -1
	tiles    []tile
	par      []int32
	sz       []int32
	ec       []int32 // number of escapes of component (root)
	log      []undo
	nodes    int64
	maxN     int64
	maxR     float64
	reach    [64]int64
	alive    int64
	dump     bool
	capped   bool
	ff       bool
	dumpNext bool
	mask     uint64
}
type undo struct {
	child, root int32
	dec         int32
}

func (E *engine) find(x int32) int32 {
	for E.par[x] != x {
		x = E.par[x]
	}
	return x
}
func (E *engine) addEsc(r int32, d int32) {
	E.ec[r] += d
	E.log = append(E.log, undo{-1, r, d})
}
func (E *engine) union(a, b int32) {
	a, b = E.find(a), E.find(b)
	if a == b {
		return
	}
	if E.sz[a] > E.sz[b] {
		a, b = b, a
	}
	E.par[a] = b
	E.sz[b] += E.sz[a]
	E.ec[b] += E.ec[a]
	E.log = append(E.log, undo{a, b, 0})
}
func (E *engine) rollback(n int) {
	for len(E.log) > n {
		u := E.log[len(E.log)-1]
		E.log = E.log[:len(E.log)-1]
		if u.child < 0 {
			E.ec[u.root] -= u.dec
		} else {
			E.par[u.child] = u.child
			E.sz[u.root] -= E.sz[u.child]
			E.ec[u.root] -= E.ec[u.child]
		}
	}
}

type mark struct {
	nv, nt, nl, ns int
	occv           [12]int32
	occw           [12]uint16
	no             int
}

func width(n int) int { return 6 - 12/n }

// place tile of shape n with a corner at vertex v, first edge direction k. returns ok and a mark for undoing
func (E *engine) place(v int32, n, k int) (mark, bool) {
	m := mark{nv: len(E.vpos), nt: len(E.tiles), nl: len(E.log), ns: len(E.par)}
	var t tile
	t.n = n
	t.k = k
	w := width(n)
	cur := v
	for i := 0; i < n; i++ {
		d := (k + i*12/n) % 12
		t.v[i] = cur
		var msk uint16
		for j := 0; j < w; j++ {
			msk |= 1 << uint((d+j)%12)
		}
		if E.occ[cur]&msk != 0 {
			E.undoGeo(m)
			return m, false
		}
		m.occv[m.no] = cur
		m.occw[m.no] = E.occ[cur]
		m.no++
		E.occ[cur] |= msk
		if !fillable(E.occ[cur]) {
			E.undoGeo(m)
			return m, false
		}
		if i < n-1 {
			q := add(E.vpos[cur], unit[d])
			nx, ok := E.vidx[q]
			if !ok {
				x, y := E.fx[cur]+ux[d], E.fy[cur]+uy[d]
				for u := range E.fx {
					dx, dy := E.fx[u]-x, E.fy[u]-y
					if dx*dx+dy*dy < 0.98 {
						E.undoGeo(m)
						return m, false
					}
				}
				nx = int32(len(E.vpos))
				E.vidx[q] = nx
				E.vpos = append(E.vpos, q)
				E.fx = append(E.fx, x)
				E.fy = append(E.fy, y)
				E.occ = append(E.occ, 0)
				E.left = append(E.left, [12]int32{-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1})
			}
			cur = nx
		}
	}
	// states
	r := k % (12 / n)
	t.st = stand[[2]int{n, r}]
	t.off = len(E.par)
	e0 := (k - r) / (12 / n)
	id := int32(len(E.tiles))
	for s := range t.st.fd {
		E.par = append(E.par, int32(t.off+s))
		E.sz = append(E.sz, 1)
		c := int32(0)
		for i := 0; i < n; i++ {
			if t.st.roll[i][s] >= 0 {
				c++
			}
		}
		E.ec = append(E.ec, c)
	}
	E.tiles = append(E.tiles, t)
	for i := 0; i < n; i++ {
		d := (k + i*12/n) % 12
		a := t.v[i]
		b := t.v[(i+1)%n]
		E.left[a][d] = id
		o := E.left[b][(d+6)%12]
		if o >= 0 {
			T := &E.tiles[o]
			ei := (e0 + i) % n
			// each roll over this edge: both sides lose an escape, valid ones unite
			r2 := T.k % (12 / T.n)
			eo := (((d+6)%12 - r2) / (12 / T.n)) % T.n
			for s := range t.st.fd {
				c := t.st.roll[ei][s]
				if c < 0 {
					continue
				}
				E.addEsc(E.find(int32(t.off+s)), -1)
				if p, ok := lookup(T.st, c); ok {
					E.union(int32(t.off+s), int32(T.off+p))
				}
			}
			for s := range T.st.fd {
				if T.st.roll[eo][s] >= 0 {
					E.addEsc(E.find(int32(T.off+s)), -1)
				}
			}
		}
	}
	return m, true
}

var tab map[*standT][]int32

func lookup(st *standT, c int32) (int, bool) {
	p := tab[st][c]
	return int(p), p >= 0
}

func fillable(o uint16) bool {
	if o == 0xfff {
		return true
	}
	// no gap of length 1
	for i := 0; i < 12; i++ {
		if o>>uint(i)&1 == 0 && o>>uint((i+1)%12)&1 == 1 && o>>uint((i+11)%12)&1 == 1 {
			return false
		}
	}
	return true
}
func (E *engine) undoGeo(m mark) {
	for i := m.no - 1; i >= 0; i-- {
		E.occ[m.occv[i]] = m.occw[i]
	}
	for i := m.nv; i < len(E.vpos); i++ {
		delete(E.vidx, E.vpos[i])
	}
	E.vpos = E.vpos[:m.nv]
	E.fx = E.fx[:m.nv]
	E.fy = E.fy[:m.nv]
	E.occ = E.occ[:m.nv]
	E.left = E.left[:m.nv]
}
func (E *engine) undoAll(m mark) {
	t := E.tiles[m.nt]
	for i := 0; i < t.n; i++ {
		E.left[t.v[i]][(t.k+i*12/t.n)%12] = -1
	}
	E.tiles = E.tiles[:m.nt]
	E.rollback(m.nl)
	E.par = E.par[:m.ns]
	E.sz = E.sz[:m.ns]
	E.ec = E.ec[:m.ns]
	E.undoGeo(m)
}

func (E *engine) good() bool {
	mask := uint64(1)<<uint(nlab) - 1
	for ti := len(E.tiles) - 1; ti >= 0; ti-- {
		T := &E.tiles[ti]
		var h uint64
		for s, l := range T.st.lab {
			if l < 0 {
				continue
			}
			b := uint64(1) << uint(l)
			if mask&b == 0 || h&b != 0 {
				continue
			}
			if E.ec[E.find(int32(T.off+s))] > 0 {
				h |= b
				if h&mask == mask {
					break
				}
			}
		}
		mask &= h
		if mask == 0 {
			return false
		}
	}
	E.mask = mask
	return true
}

// critical: tile whose components have the fewest ways out; returns the end vertex of such a way out that is nearest to the origin
func (E *engine) critical() int {
	E.good()
	bt, bc := -1, int32(1<<30)
	var roots []int32
	for ti := range E.tiles {
		T := &E.tiles[ti]
		roots = roots[:0]
		var sum int32
		for s, l := range T.st.lab {
			if l < 0 || E.mask>>uint(l)&1 == 0 {
				continue
			}
			r := E.find(int32(T.off + s))
			if E.ec[r] <= 0 {
				continue
			}
			dup := false
			for _, q := range roots {
				dup = dup || q == r
			}
			if !dup {
				roots = append(roots, r)
				sum += E.ec[r]
			}
			if sum >= bc {
				break
			}
		}
		if sum < bc {
			bc = sum
			bt = ti
		}
	}
	T := &E.tiles[bt]
	rs := map[int32]bool{}
	for s, l := range T.st.lab {
		if l >= 0 && E.mask>>uint(l)&1 == 1 {
			r := E.find(int32(T.off + s))
			if E.ec[r] > 0 {
				rs[r] = true
			}
		}
	}
	best := -1
	bd := 1e18
	for ui := range E.tiles {
		U := &E.tiles[ui]
		q := 12 / U.n
		r := U.k % q
		for i := 0; i < U.n; i++ {
			d := (U.k + i*q) % 12
			a, b := U.v[i], U.v[(i+1)%U.n]
			if E.left[b][(d+6)%12] >= 0 {
				continue
			}
			e := ((d - r) / q) % U.n
			hit := false
			for s := range U.st.fd {
				if U.st.roll[e][s] >= 0 && rs[E.find(int32(U.off+s))] {
					hit = true
					break
				}
			}
			if !hit {
				continue
			}
			for _, v := range [2]int32{a, b} {
				ds := E.fx[v]*E.fx[v] + E.fy[v]*E.fy[v]
				if ds < bd-1e-9 {
					bd = ds
					best = int(v)
				}
			}
		}
	}
	return best
}

func (E *engine) rec() {
	E.nodes++
	if E.nodes > E.maxN {
		E.capped = true
		return
	}
	best := -1
	bd := 1e18
	for v := range E.occ {
		if E.occ[v] != 0xfff {
			d := E.fx[v]*E.fx[v] + E.fy[v]*E.fy[v]
			if d < bd-1e-9 {
				bd = d
				best = v
			}
		}
	}
	r := math.Sqrt(bd)
	if E.ff {
		if b := E.critical(); b >= 0 {
			best = b
		}
	}
	for i := 0; i < 64 && float64(i)/2 <= r; i++ {
		E.reach[i]++
	}
	if r > E.maxR {
		E.alive++
		if E.dump {
			E.print()
		}
		return
	}
	o := E.occ[best]
	s := 0
	for ; s < 12; s++ {
		if o>>uint(s)&1 == 0 && o>>uint((s+11)%12)&1 == 1 {
			break
		}
	}
	for _, n := range E.shapes {
		m, ok := E.place(int32(best), n, s)
		if !ok {
			continue
		}
		if E.good() {
			E.rec()
		}
		E.undoAll(m)
		if E.capped {
			return
		}
	}
}
func (E *engine) print() {
	var sb strings.Builder
	for _, t := range E.tiles {
		fmt.Fprintf(&sb, "%d:%d,%d,%d,%d:%d ", t.n, E.vpos[t.v[0]][0], E.vpos[t.v[0]][1], E.vpos[t.v[0]][2], E.vpos[t.v[0]][3], t.k)
	}
	fmt.Println("PATCH", sb.String())
}

func main() {
	a := os.Args[1:]
	for _, s := range strings.Split(a[1], ",") {
		run(append([]string{a[0], s}, a[2:]...))
	}
}
func run(a []string) {
	nlab = 0
	raw, _ := os.ReadFile(a[0])
	var all map[string]Solid
	if json.Unmarshal(raw, &all) != nil {
		panic("json")
	}
	P, ok := all[a[1]]
	if !ok {
		panic("no solid")
	}
	E := &engine{vidx: map[P4]int32{}, dump: len(a) > 6 && a[6] == "dump", ff: len(a) > 6 && a[6] == "ff"}
	use := map[int]bool{}
	for _, c := range a[2] {
		n := int(c - '0')
		E.shapes = append(E.shapes, n)
		use[n] = true
	}
	E.maxR, _ = strconv.ParseFloat(a[4], 64)
	E.maxN, _ = strconv.ParseInt(a[5], 10, 64)
	unit[0] = P4{1, 0, 0, 0}
	for i := 1; i < 12; i++ {
		u := unit[i-1] // times zeta: zeta^4 = zeta^2-1
		unit[i] = P4{-u[3], u[0], u[1] + u[3], u[2]}
	}
	for i := range ux {
		ux[i] = math.Cos(float64(i) * math.Pi / 6)
		uy[i] = math.Sin(float64(i) * math.Pi / 6)
	}
	// abstract orientation graph over all faces with usable shapes, restricted to the shapes of this run
	lab := map[[2]int]int{}
	F := len(P.Size)
	rollTo := func(f, d, i int) (int, int, bool) {
		g, j := P.Adj[f][i][0], P.Adj[f][i][1]
		if !use[P.Size[g]] {
			return 0, 0, false
		}
		return g, ((d-i*(12/P.Size[f])+6+j*(12/P.Size[g]))%12 + 12) % 12, true
	}
	for f := 0; f < F; f++ {
		if !use[P.Size[f]] {
			continue
		}
		for d := 0; d < 12; d++ {
			if _, ok := lab[[2]int{f, d}]; ok {
				continue
			}
			st := [][2]int{{f, d}}
			lab[[2]int{f, d}] = nlab
			for len(st) > 0 {
				x := st[len(st)-1]
				st = st[:len(st)-1]
				for i := 0; i < P.Size[x[0]]; i++ {
					if g, d2, ok := rollTo(x[0], x[1], i); ok {
						if _, ok := lab[[2]int{g, d2}]; !ok {
							lab[[2]int{g, d2}] = nlab
							st = append(st, [2]int{g, d2})
						}
					}
				}
			}
			nlab++
		}
	}
	// a label can only serve if its component has every shape of the seed: the seed is part of the tiling
	have := make([]map[int]bool, nlab)
	for x, l := range lab {
		if have[l] == nil {
			have[l] = map[int]bool{}
		}
		have[l][P.Size[x[0]]] = true
	}
	ren := make([]int, nlab)
	cnt := 0
	for l := range ren {
		ren[l] = -1
		okl := true
		seedShapes := a[3][1:]
		for _, c := range seedShapes {
			okl = okl && have[l][int(c-'0')]
		}
		if okl {
			ren[l] = cnt
			cnt++
		}
	}
	for x, l := range lab {
		lab[x] = ren[l]
	}
	nlab = cnt
	if nlab > 63 {
		panic("labels")
	}
	stand = map[[2]int]*standT{}
	tab = map[*standT][]int32{}
	for _, n := range E.shapes {
		q := 12 / n
		for r := 0; r < q; r++ {
			S := &standT{n: n}
			t := make([]int32, F*12)
			for i := range t {
				t[i] = -1
			}
			for f := 0; f < F; f++ {
				if P.Size[f] != n {
					continue
				}
				for d := 0; d < 12; d++ {
					if ((d-(r+6))%q+q)%q == 0 {
						t[f*12+d] = int32(len(S.fd))
						S.fd = append(S.fd, [2]int{f, d})
						S.lab = append(S.lab, lab[[2]int{f, d}])
					}
				}
			}
			S.roll = make([][]int32, n)
			for e := 0; e < n; e++ {
				th := (r + e*q + 6) % 12 // clockwise direction of that edge
				S.roll[e] = make([]int32, len(S.fd))
				for s, x := range S.fd {
					i := (((x[1]-th)%12 + 12) % 12) / q
					S.roll[e][s] = -1
					if g, d2, ok := rollTo(x[0], x[1], i); ok {
						S.roll[e][s] = int32(g*12 + d2)
					}
				}
			}
			stand[[2]int{n, r}] = S
			tab[S] = t
		}
	}
	E.vpos = []P4{{}}
	E.vidx[P4{}] = 0
	E.fx = []float64{0}
	E.fy = []float64{0}
	E.occ = []uint16{0}
	E.left = [][12]int32{{-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1}}
	// seed
	seed := a[3]
	k := 0
	okSeed := true
	for _, c := range seed[1:] {
		n := int(c - '0')
		if _, ok := E.place(0, n, k); !ok {
			panic("bad seed")
		}
		okSeed = okSeed && E.good()
		k += width(n)
	}
	if okSeed {
		E.rec()
	}
	var sb strings.Builder
	for i := 2; i < 64 && E.reach[i] > 0; i += 1 {
		fmt.Fprintf(&sb, "%g:%d ", float64(i)/2, E.reach[i])
	}
	res := "EXHAUSTED"
	if E.capped {
		res = "CAPPED"
	} else if E.alive > 0 {
		res = "ALIVE"
	}
	fmt.Printf("%s\t%s\t%s\t%s\tR=%g\tnodes=%d\talive=%d\t%s\n", a[1], a[2], seed, res, E.maxR, E.nodes, E.alive, sb.String())
}
