// Proposition 10.1 and the comparison with Tables 2, 3, 4 of Baes et al. Integer arithmetic only (ring Z[zeta_24], translation lattices as integer matrices).
// CATALOGUE = folder files/tessellations/k-uniform of a clone of tes-catalog, DATA = folder written by source_data.py.
//
//	build CATALOGUE KMIN KMAX   parse the catalogue, make exact quotients, verify (vertex cycles, Euler, area = det), k, pairwise distinct
//	build CATALOGUE 1 1 raw     control: the file eu 488.tes with its own labels must be rejected
//	source CATALOGUE DATA       the solids of Baes et al. on their 131 tilings: pairs per class, plane pairs by name
//	sweep CATALOGUE KMIN KMAX   the 87 solids of Table 1 on every compatible catalogue tiling
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

var catalogue string
var raw bool // control: read the file eu 488.tes with its own labels

// ---------- ring Z[z], z = exp(2 pi i / 24), z^8 = z^4 - 1 ----------
type V [8]int

var unit [24]V

func init() {
	unit[0][0] = 1
	for i := 1; i < 24; i++ {
		unit[i] = mulz(unit[i-1])
	}
}
func mulz(a V) V {
	var b V
	for i := 0; i < 7; i++ {
		b[i+1] = a[i]
	}
	b[0] -= a[7]
	b[4] += a[7]
	return b
}
func add(a, b V) V {
	for i := range a {
		a[i] += b[i]
	}
	return a
}
func sub(a, b V) V {
	for i := range a {
		a[i] -= b[i]
	}
	return a
}
func mul(a, b V) V {
	var r V
	for i := 0; i < 8; i++ {
		if a[i] != 0 {
			for j := 0; j < 8; j++ {
				r[j] += a[i] * b[j]
			}
		}
		if i < 7 {
			b = mulz(b)
		}
	}
	return r
}
func conj(a V) V {
	var r V
	for i := 0; i < 8; i++ {
		u := unit[(24-i)%24]
		for j := range r {
			r[j] += a[i] * u[j]
		}
	}
	return r
}
func scal(a V, k int) V {
	for i := range a {
		a[i] *= k
	}
	return a
}
func md(a, n int) int { return ((a % n) + n) % n }
func fdiv(a, b int) int {
	q := a / b
	if a%b != 0 && (a < 0) != (b < 0) {
		q--
	}
	return q
}

// ---------- tilings ----------
type Tiling struct {
	name   string
	k      int         // from the folder
	n      []int       // tile sizes
	nbT    [][12]int32 // neighbour over ccw edge e
	nbE    [][12]int32
	nbX    [][12]int32 // lattice offset
	nbY    [][12]int32
	mask   uint32
	korb   int
	canon  string
	flagcl int
	basis  [2]V
	pos    []V   // start vertex of ccw edge 0
	dir    []int // direction of ccw edge 0
}

var ext = map[int]int{3: 8, 4: 6, 6: 4, 8: 3, 12: 2} // exterior angles in units of 15 degrees

type gedge struct{ t, i int }
type glue struct {
	to     gedge
	mirror bool
}

var reTok = regexp.MustCompile(`^(\d+)('*)(?:@(\d+))?$`)
var reG = regexp.MustCompile(`([(\[])([^)\]]*)([)\]])`)
var reNum = regexp.MustCompile(`\d+`)

func parseTes(path string) (sz, per []int, g map[gedge]glue, err error) {
	b, e := os.ReadFile(path)
	if e != nil {
		return nil, nil, nil, e
	}
	if !raw && strings.HasSuffix(path, "/01/eu 488.tes") { // the file's labels are not consistent round a vertex (cycle 720 degrees); same tiling, consistent labels
		b = []byte("e2.\nunittile(135,135,135,135,135,135,135,135)\nunittile(90,90,90,90)\nconway(\"(0 0')(1)\")\nrepeat(0,4)\nrepeat(1,4)")
	}
	rep := map[int]int{}
	con := ""
	for _, l := range strings.Split(string(b), "\n") {
		l = strings.TrimSpace(l)
		switch {
		case strings.HasPrefix(l, "##"), l == "", l == "e2.", l == "angleunit(deg)":
		case strings.HasPrefix(l, "unittile"):
			a := reNum.FindAllString(l, -1)
			n := len(a)
			if ext[n] == 0 {
				return nil, nil, nil, fmt.Errorf("size %d", n)
			}
			for _, x := range a {
				if v, _ := strconv.Atoi(x); v != 180-15*ext[n] {
					return nil, nil, nil, fmt.Errorf("angle %s in %d-gon", x, n)
				}
			}
			sz = append(sz, n)
		case strings.HasPrefix(l, "repeat"):
			a := reNum.FindAllString(l, -1)
			t, _ := strconv.Atoi(a[0])
			q, _ := strconv.Atoi(a[1])
			rep[t] = q
		case strings.HasPrefix(l, "conway"):
			con = l[strings.Index(l, "\"")+1 : strings.LastIndex(l, "\"")]
		default:
			return nil, nil, nil, fmt.Errorf("line %q", l)
		}
	}
	for t, n := range sz {
		q := rep[t]
		if q == 0 {
			q = 1
		}
		if n%q != 0 {
			return nil, nil, nil, fmt.Errorf("repeat")
		}
		per = append(per, n/q)
	}
	g = map[gedge]glue{}
	edge := func(tok string) (gedge, error) {
		m := reTok.FindStringSubmatch(tok)
		if m == nil {
			return gedge{}, fmt.Errorf("token %q", tok)
		}
		i, _ := strconv.Atoi(m[1])
		t := len(m[2])
		if m[3] != "" {
			t, _ = strconv.Atoi(m[3])
		}
		if t >= len(sz) || i >= per[t] {
			return gedge{}, fmt.Errorf("edge range %q", tok)
		}
		return gedge{t, i}, nil
	}
	rest := con
	for _, m := range reG.FindAllStringSubmatch(con, -1) {
		rest = strings.Replace(rest, m[0], "", 1)
		f := strings.Fields(m[2])
		if len(f) < 1 || len(f) > 2 || (m[1] == "(") != (m[3] == ")") {
			return nil, nil, nil, fmt.Errorf("group %q", m[0])
		}
		a, e := edge(f[0])
		if e != nil {
			return nil, nil, nil, e
		}
		b := a
		if len(f) == 2 {
			if b, e = edge(f[1]); e != nil {
				return nil, nil, nil, e
			}
		}
		if _, ok := g[a]; ok {
			return nil, nil, nil, fmt.Errorf("edge glued twice")
		}
		g[a] = glue{b, m[1] == "["}
		if b != a {
			if _, ok := g[b]; ok {
				return nil, nil, nil, fmt.Errorf("edge glued twice")
			}
			g[b] = glue{a, m[1] == "["}
		}
	}
	if strings.TrimSpace(rest) != "" {
		return nil, nil, nil, fmt.Errorf("conway rest %q", rest)
	}
	c := 0
	for _, p := range per {
		c += p
	}
	if c != len(g) {
		return nil, nil, nil, fmt.Errorf("unglued edges %d %d", c, len(g))
	}
	return
}

// Hermite basis of the Z-span of vectors
func hnf(vs []V) []V {
	var B []V
	w := append([]V(nil), vs...)
	for c := 0; c < 8; c++ {
		for {
			best := -1
			cnt := 0
			for i, v := range w {
				if v[c] != 0 {
					cnt++
					if best < 0 || abs(v[c]) < abs(w[best][c]) {
						best = i
					}
				}
			}
			if cnt == 0 {
				break
			}
			if cnt == 1 {
				p := w[best]
				if p[c] < 0 {
					p = scal(p, -1)
				}
				B = append(B, p)
				w = append(w[:best], w[best+1:]...)
				break
			}
			for i := range w {
				if i != best && w[i][c] != 0 {
					w[i] = sub(w[i], scal(w[best], fdiv(w[i][c], w[best][c])))
				}
			}
		}
		// drop zero vectors
		k := 0
		for _, v := range w {
			if v != (V{}) {
				w[k] = v
				k++
			}
		}
		w = w[:k]
	}
	return B
}
func abs(a int) int {
	if a < 0 {
		return -a
	}
	return a
}

type rawEdge struct {
	t, e int
	d    V
}

// finish: raw[i][k] neighbour with exact translation vector (already in ccw edge numbering)
func (T *Tiling) finish(raw [][]rawEdge) error {
	var gens []V
	seen := map[V]bool{}
	for _, r := range raw {
		for _, x := range r {
			if x.d != (V{}) && !seen[x.d] {
				seen[x.d] = true
				gens = append(gens, x.d)
			}
		}
	}
	B := hnf(gens)
	if len(B) != 2 {
		return fmt.Errorf("lattice rank %d", len(B))
	}
	T.basis = [2]V{B[0], B[1]}
	piv := func(v V) int {
		for c := range v {
			if v[c] != 0 {
				return c
			}
		}
		return -1
	}
	p0, p1 := piv(B[0]), piv(B[1])
	N := len(raw)
	T.nbT = make([][12]int32, N)
	T.nbE = make([][12]int32, N)
	T.nbX = make([][12]int32, N)
	T.nbY = make([][12]int32, N)
	for i, r := range raw {
		for e, x := range r {
			d := x.d
			a := fdiv(d[p0], B[0][p0])
			d = sub(d, scal(B[0], a))
			b := fdiv(d[p1], B[1][p1])
			d = sub(d, scal(B[1], b))
			if d != (V{}) {
				return fmt.Errorf("not in lattice")
			}
			T.nbT[i][e], T.nbE[i][e], T.nbX[i][e], T.nbY[i][e] = int32(x.t), int32(x.e), int32(a), int32(b)
		}
	}
	for _, n := range T.n {
		T.mask |= 1 << uint(n)
	}
	return T.verify()
}

func (T *Tiling) verify() error {
	N := len(T.n)
	E2 := 0
	for i := 0; i < N; i++ {
		E2 += T.n[i]
		for e := 0; e < T.n[i]; e++ {
			j, f := T.nbT[i][e], T.nbE[i][e]
			if T.nbT[j][f] != int32(i) || T.nbE[j][f] != int32(e) || T.nbX[j][f] != -T.nbX[i][e] || T.nbY[j][f] != -T.nbY[i][e] {
				return fmt.Errorf("gluing not symmetric")
			}
			if md(T.dir[i]+e*ext[T.n[i]]+12-T.dir[j]-int(f)*ext[T.n[j]], 24) != 0 {
				return fmt.Errorf("directions")
			}
		}
	}
	// vertex cycles: (i,e) = corner at the start of ccw edge e; cross edge e, next corner is start of the following edge
	seen := make([][12]bool, N)
	vert := 0
	for i := 0; i < N; i++ {
		for e := 0; e < T.n[i]; e++ {
			if seen[i][e] {
				continue
			}
			vert++
			a, x, y := 0, int32(0), int32(0)
			ci, ce := i, e
			for {
				seen[ci][ce] = true
				a += 12 - ext[T.n[ci]]
				x += T.nbX[ci][ce]
				y += T.nbY[ci][ce]
				j, f := int(T.nbT[ci][ce]), int(T.nbE[ci][ce])
				ci, ce = j, (f+1)%T.n[j]
				if ci == i && ce == e {
					break
				}
			}
			if a != 24 || x != 0 || y != 0 {
				return fmt.Errorf("vertex cycle angle %d offset %d %d", a, x, y)
			}
		}
	}
	if E2%2 != 0 || vert-E2/2+N != 0 {
		return fmt.Errorf("euler")
	}
	// 4*area of the tiles, in the ring; compare with the determinant
	s3 := add(unit[2], unit[22])
	s2 := add(unit[3], unit[21])
	var A V
	one := unit[0]
	for _, n := range T.n {
		switch n {
		case 3:
			A = add(A, s3)
		case 4:
			A = add(A, scal(one, 4))
		case 6:
			A = add(A, scal(s3, 6))
		case 8:
			A = add(A, add(scal(one, 8), scal(s2, 8)))
		case 12:
			A = add(A, add(scal(one, 24), scal(s3, 12)))
		}
	}
	// conj(a) b - a conj(b) = 2 i det ; times 2 = i * 4 det
	c := mul(conj(T.basis[0]), T.basis[1])
	D := scal(sub(c, conj(c)), 2)
	iA := mul(unit[6], A)
	if D != iA && D != scal(iA, -1) {
		return fmt.Errorf("area")
	}
	return nil
}

func buildTes(path string, k int) (*Tiling, error) {
	sz, per, g, err := parseTes(path)
	if err != nil {
		return nil, err
	}
	// node: tile type t, orientation o (+1: file order runs clockwise), direction of the file's edge 0 reduced by the rotation of the tile
	type node struct{ t, o, d int }
	idx := map[node]int{}
	var nodes []node
	var pos []V // start of file edge 0
	T := &Tiling{name: path, k: k}
	walk := func(nd node, p V, k int) (V, int) { // start vertex and direction of file edge k
		n := sz[nd.t]
		for j := 0; j < k; j++ {
			p = add(p, unit[md(nd.d-nd.o*j*ext[n], 24)])
		}
		return p, md(nd.d-nd.o*k*ext[n], 24)
	}
	idx[node{0, 1, 0}] = 0
	nodes = append(nodes, node{0, 1, 0})
	pos = append(pos, V{})
	canonStep := func(t int) int { return per[t] * ext[sz[t]] }
	{
		s := canonStep(0)
		_ = s
	}
	type fe struct {
		t, e int
		d    V
	}
	var fr [][]fe
	for q := 0; q < len(nodes); q++ {
		nd := nodes[q]
		n := sz[nd.t]
		row := make([]fe, n)
		for e := 0; e < n; e++ {
			s, d := walk(nd, pos[q], e)
			gl := g[gedge{nd.t, e % per[nd.t]}]
			t2, i2 := gl.to.t, gl.to.i
			n2 := sz[t2]
			o2 := nd.o
			d2 := md(d+12, 24)
			s2 := add(s, unit[d])
			if gl.mirror {
				o2 = -nd.o
				d2 = d
				s2 = s
			}
			// direction and start of file edge 0 of the neighbour
			d0 := md(d2+o2*i2*ext[n2], 24)
			// canonical representative: shift file index by m*per so that direction is minimal
			bestd, bestm := 99, 0
			for m := 0; m < n2/per[t2]; m++ {
				dd := md(d0-o2*m*per[t2]*ext[n2], 24)
				if dd < bestd {
					bestd, bestm = dd, m
				}
			}
			nn := node{t2, o2, bestd}
			ei := md(i2-bestm*per[t2], n2) // index of the shared edge in canonical numbering
			w, dw := walk(nn, V{}, ei)
			if dw != d2 {
				return nil, fmt.Errorf("internal direction")
			}
			p := sub(s2, w)
			j, ok := idx[nn]
			if !ok {
				j = len(nodes)
				idx[nn] = j
				nodes = append(nodes, nn)
				pos = append(pos, p)
			}
			row[e] = fe{j, ei, sub(p, pos[j])}
		}
		fr = append(fr, row)
	}
	// ccw numbering: o=+1 is clockwise in the file. ccw edge c of a clockwise tile = file edge n-1-c reversed; for o=-1 identical.
	conv := func(i, e int) int {
		if nodes[i].o == 1 {
			return sz[nodes[i].t] - 1 - e
		}
		return e
	}
	raw := make([][]rawEdge, len(nodes))
	for i, nd := range nodes {
		n := sz[nd.t]
		T.n = append(T.n, n)
		raw[i] = make([]rawEdge, n)
		for e, x := range fr[i] {
			raw[i][conv(i, e)] = rawEdge{x.t, conv(x.t, x.e), x.d}
		}
		if nd.o == 1 {
			s, d := walk(nd, pos[i], n-1)
			T.pos = append(T.pos, add(s, unit[d]))
			T.dir = append(T.dir, md(d+12, 24))
		} else {
			T.pos = append(T.pos, pos[i])
			T.dir = append(T.dir, nd.d)
		}
	}
	if err := T.finish(raw); err != nil {
		return nil, err
	}
	return T, nil
}

// tilings of the source: tile -> list of [neighbour, pairing id] in clockwise order
func buildAuthor(name string, L [][][2]int) (*Tiling, error) {
	N := len(L)
	T := &Tiling{name: name}
	T.k, _ = strconv.Atoi(name[:1])
	partner := make([][]int, N) // unique partner index or -1
	cand := func(u, e int) []int {
		v, k := L[u][e][0], L[u][e][1]
		var c []int
		for f, x := range L[v] {
			if x[0] == u && (x[1] == k || x[1] == -k) && !(v == u && f == e) {
				c = append(c, f)
			}
		}
		return c
	}
	for u := range L {
		partner[u] = make([]int, len(L[u]))
		for e := range L[u] {
			c := cand(u, e)
			partner[u][e] = -1
			if len(c) == 1 {
				partner[u][e] = c[0]
			}
			if len(c) == 0 {
				return nil, fmt.Errorf("no partner")
			}
		}
	}
	dir := make([]int, N) // direction of clockwise edge 0
	pos := make([]V, N)
	done := make([]bool, N)
	done[0] = true
	walk := func(u, k int) (V, int) {
		p := pos[u]
		n := len(L[u])
		for j := 0; j < k; j++ {
			p = add(p, unit[md(dir[u]-j*ext[n], 24)])
		}
		return p, md(dir[u]-k*ext[n], 24)
	}
	for ch := true; ch; {
		ch = false
		for u := 0; u < N; u++ {
			if !done[u] {
				continue
			}
			for e := range L[u] {
				v := L[u][e][0]
				f := partner[u][e]
				if done[v] || f < 0 {
					continue
				}
				s, d := walk(u, e)
				s2, d2 := add(s, unit[d]), md(d+12, 24)
				n2 := len(L[v])
				dir[v] = md(d2+f*ext[n2], 24)
				pos[v] = V{}
				w, _ := walk(v, f)
				pos[v] = sub(s2, w)
				done[v] = true
				ch = true
			}
		}
	}
	raw := make([][]rawEdge, N)
	for u := range L {
		if !done[u] {
			return nil, fmt.Errorf("unreached tile")
		}
		n := len(L[u])
		T.n = append(T.n, n)
		raw[u] = make([]rawEdge, n)
		s, d := walk(u, n-1)
		T.pos = append(T.pos, add(s, unit[d]))
		T.dir = append(T.dir, md(d+12, 24))
	}
	for u := range L {
		n := len(L[u])
		for e := range L[u] {
			v := L[u][e][0]
			s, d := walk(u, e)
			s2 := add(s, unit[d])
			ok := 0
			for _, f := range cand(u, e) {
				w, dw := walk(v, f)
				if dw == md(d+12, 24) {
					ok++
					raw[u][n-1-e] = rawEdge{v, len(L[v]) - 1 - f, sub(s2, w)}
				}
			}
			if ok != 1 {
				return nil, fmt.Errorf("partner of tile %d edge %d: %d fits", u, e, ok)
			}
		}
	}
	if err := T.finish(raw); err != nil {
		return nil, err
	}
	return T, nil
}

// ---------- full symmetry group of the tiling by exact partition refinement of flags ----------
func mix(h uint64) uint64 {
	h ^= h >> 31
	h *= 0x9E3779B97F4A7C15
	h ^= h >> 29
	h *= 0xBF58476D1CE4E5B9
	h ^= h >> 32
	return h
}
func refine(label []uint64, s [][]int32) ([]int32, int) {
	n := len(label)
	cur := append([]uint64(nil), label...)
	cnt := 0
	cl := make([]int32, n)
	count := func() int {
		m := make(map[uint64]int32, 64)
		for i, h := range cur {
			c, ok := m[h]
			if !ok {
				c = int32(len(m))
				m[h] = c
			}
			cl[i] = c
		}
		return len(m)
	}
	cnt = count()
	nx := make([]uint64, n)
	for {
		for i := range cur {
			h := mix(cur[i] + 0x1234567)
			for _, t := range s {
				h = mix(h*3 + cur[t[i]])
			}
			nx[i] = h
		}
		cur, nx = nx, cur
		c := count()
		if c == cnt {
			break
		}
		cnt = c
	}
	// exact check: labels constant on classes and classes stable
	rep := make([]int32, cnt)
	for i := range rep {
		rep[i] = -1
	}
	for i := range cl {
		r := rep[cl[i]]
		if r < 0 {
			rep[cl[i]] = int32(i)
			continue
		}
		if label[r] != label[i] {
			panic("hash collision")
		}
		for _, t := range s {
			if cl[t[r]] != cl[t[i]] {
				panic("hash collision")
			}
		}
	}
	return cl, cnt
}

func (T *Tiling) symmetry() {
	N := len(T.n)
	base := make([]int, N+1)
	for i, n := range T.n {
		base[i+1] = base[i] + 2*n
	}
	F := base[N]
	s0, s1, s2 := make([]int32, F), make([]int32, F), make([]int32, F)
	lab := make([]uint64, F)
	for i, n := range T.n {
		for e := 0; e < n; e++ {
			a, b := base[i]+2*e, base[i]+2*e+1 // start, end
			lab[a], lab[b] = uint64(n), uint64(n)
			s0[a], s0[b] = int32(b), int32(a)
			p := base[i] + 2*((e+n-1)%n) + 1
			s1[a], s1[p] = int32(p), int32(a)
			j, f := int(T.nbT[i][e]), int(T.nbE[i][e])
			s2[a] = int32(base[j] + 2*f + 1)
			s2[b] = int32(base[j] + 2*f)
		}
	}
	cl, C := refine(lab, [][]int32{s0, s1, s2})
	T.flagcl = C
	q := [3][]int32{make([]int32, C), make([]int32, C), make([]int32, C)}
	sz := make([]int, C)
	for i := 0; i < F; i++ {
		c := cl[i]
		q[0][c], q[1][c], q[2][c] = cl[s0[i]], cl[s1[i]], cl[s2[i]]
		sz[c] = int(lab[i])
	}
	// vertex orbits
	par := make([]int, C)
	for i := range par {
		par[i] = i
	}
	var find func(int) int
	find = func(x int) int {
		for par[x] != x {
			x = par[x]
		}
		return x
	}
	for c := 0; c < C; c++ {
		par[find(c)] = find(int(q[1][c]))
		par[find(c)] = find(int(q[2][c]))
	}
	for c := 0; c < C; c++ {
		if find(c) == c {
			T.korb++
		}
	}
	best := ""
	num := make([]int, C)
	for r := 0; r < C; r++ {
		for i := range num {
			num[i] = -1
		}
		ord := []int{r}
		num[r] = 0
		var sb strings.Builder
		for x := 0; x < len(ord); x++ {
			c := ord[x]
			sb.WriteByte(byte(sz[c]))
			for t := 0; t < 3; t++ {
				d := int(q[t][c])
				if num[d] < 0 {
					num[d] = len(ord)
					ord = append(ord, d)
				}
				sb.WriteByte(byte(num[d]))
				sb.WriteByte(byte(num[d] >> 8))
			}
		}
		if s := sb.String(); best == "" || s < best {
			best = s
		}
	}
	T.canon = best
}

// ---------- solids ----------
type Solid struct {
	name     string
	size     []uint64 // per half-edge
	next, tw []int32
	face     []int
	idx      []int
	mask     uint32
	faces    [][]int
	auto     map[uint32]*Auto
	mu       sync.Mutex
}
type Auto struct {
	size  []int
	next  [][12]int32 // next^e
	prev  [][12]int32 // prev^e
	tw    []int32
	bySz  [13][]int32
	where []int32 // index within its size list
	rep   []int32 // a representative half-edge of the solid
}

func readSolids(path string) []*Solid {
	b, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	L := strings.Split(strings.TrimSpace(string(b)), "\n")
	var out []*Solid
	for i := 0; i < len(L); {
		f := strings.Fields(L[i])
		n, _ := strconv.Atoi(f[2])
		S := &Solid{name: f[1], auto: map[uint32]*Auto{}}
		m := map[[2]int]int32{}
		for k := 0; k < n; k++ {
			var vs []int
			for _, x := range strings.Fields(L[i+1+k]) {
				v, _ := strconv.Atoi(x)
				vs = append(vs, v)
			}
			S.faces = append(S.faces, vs)
			b := len(S.size)
			S.mask |= 1 << uint(len(vs))
			for e := range vs {
				S.size = append(S.size, uint64(len(vs)))
				S.next = append(S.next, int32(b+(e+1)%len(vs)))
				S.face = append(S.face, k)
				S.idx = append(S.idx, e)
				m[[2]int{vs[e], vs[(e+1)%len(vs)]}] = int32(b + e)
			}
		}
		S.tw = make([]int32, len(S.size))
		for k, v := range m {
			t, ok := m[[2]int{k[1], k[0]}]
			if !ok {
				panic("open edge")
			}
			S.tw[v] = t
		}
		out = append(out, S)
		i += n + 1
	}
	return out
}

func (S *Solid) automaton(mask uint32) *Auto {
	mask &= S.mask
	S.mu.Lock()
	defer S.mu.Unlock()
	if a, ok := S.auto[mask]; ok {
		return a
	}
	n := len(S.size)
	lab := make([]uint64, n)
	nx, tw := append([]int32(nil), S.next...), append([]int32(nil), S.tw...)
	for i := range lab {
		if mask>>uint(S.size[i])&1 == 1 {
			lab[i] = S.size[i]
		} else {
			nx[i], tw[i] = int32(i), int32(i)
		}
	}
	cl, C := refine(lab, [][]int32{nx, tw})
	A := &Auto{size: make([]int, C), next: make([][12]int32, C), prev: make([][12]int32, C), tw: make([]int32, C), where: make([]int32, C), rep: make([]int32, C)}
	n1 := make([]int32, C)
	for i := range cl {
		c := cl[i]
		A.size[c] = int(lab[i])
		n1[c] = cl[nx[i]]
		A.tw[c] = cl[tw[i]]
		A.rep[c] = int32(i)
	}
	for c := 0; c < C; c++ {
		s := A.size[c]
		if s == 0 {
			continue
		}
		A.where[c] = int32(len(A.bySz[s]))
		A.bySz[s] = append(A.bySz[s], int32(c))
		x := int32(c)
		for e := 0; e < s; e++ {
			A.next[c][e] = x
			A.prev[c][(s-e)%s] = x
			x = n1[x]
		}
		if x != int32(c) {
			panic("face orbit")
		}
	}
	S.auto[mask] = A
	return A
}

// ---------- roller ----------
type lat struct{ a, b, d int } // rows (a,b),(0,d); a>0 or 0; d>0 or 0

func (l *lat) red(x, y int) (int, int) {
	if l.a > 0 {
		q := fdiv(x, l.a)
		x -= q * l.a
		y -= q * l.b
	}
	if x == 0 || l.a > 0 {
		if l.d > 0 {
			y = md(y, l.d)
		}
	}
	return x, y
}
func (l *lat) add(x, y int) {
	x, y = l.red(x, y)
	for x != 0 {
		if l.a == 0 {
			if x < 0 {
				x, y = -x, -y
			}
			l.a, l.b = x, y
			x, y = 0, 0
			break
		}
		// 0 < x < a : swap
		l.a, x = x, l.a
		l.b, y = y, l.b
		q := fdiv(x, l.a)
		x -= q * l.a
		y -= q * l.b
	}
	if y != 0 {
		y = abs(y)
		for y != 0 {
			l.d, y = y, md(l.d, y)
		}
	}
	if l.d > 0 {
		l.b = md(l.b, l.d)
	}
}
func (l *lat) rank() int {
	r := 0
	if l.a > 0 {
		r++
	}
	if l.d > 0 {
		r++
	}
	return r
}

type Result struct {
	class    int // 0 none/bounded 1 band 2 hollow 3 plane
	num, den int // best coverage of a rank 2 component
	plane    int // number of plane components (of the reduced state graph)
	stTile   int
	stH      int32
}
type work struct {
	seen []int32
	x, y []int
	q    []int32
	cov  []bool
}

func roll(T *Tiling, A *Auto, w *work) Result {
	N := len(T.n)
	base := make([]int, N+1)
	for i, n := range T.n {
		base[i+1] = base[i] + len(A.bySz[n])
	}
	S := base[N]
	if cap(w.seen) < S {
		w.seen = make([]int32, S)
		w.x = make([]int, S)
		w.y = make([]int, S)
	}
	w.seen = w.seen[:S]
	for i := range w.seen {
		w.seen[i] = 0
	}
	tileOf := make([]int32, S)
	for i := 0; i < N; i++ {
		for s := base[i]; s < base[i+1]; s++ {
			tileOf[s] = int32(i)
		}
	}
	res := Result{den: 1}
	for s0 := 0; s0 < S; s0++ {
		if w.seen[s0] != 0 {
			continue
		}
		w.q = append(w.q[:0], int32(s0))
		w.seen[s0] = 1
		w.x[s0], w.y[s0] = 0, 0
		var L lat
		for h := 0; h < len(w.q); h++ {
			s := int(w.q[h])
			i := tileOf[s]
			n := T.n[i]
			c := A.bySz[n][s-base[i]]
			for e := 0; e < n; e++ {
				t := A.tw[A.prev[c][e]]
				j := T.nbT[i][e]
				if A.size[t] != T.n[j] {
					continue
				}
				c2 := A.next[t][T.nbE[i][e]]
				s2 := base[j] + int(A.where[c2])
				x, y := w.x[s]+int(T.nbX[i][e]), w.y[s]+int(T.nbY[i][e])
				if w.seen[s2] == 0 {
					w.seen[s2] = 1
					w.x[s2], w.y[s2] = x, y
					w.q = append(w.q, int32(s2))
				} else if x != w.x[s2] || y != w.y[s2] {
					L.add(x-w.x[s2], y-w.y[s2])
				}
			}
		}
		rk := L.rank()
		cls := rk
		if rk == 2 {
			D := L.a * L.d
			if cap(w.cov) < N*D {
				w.cov = make([]bool, N*D)
			}
			w.cov = w.cov[:N*D]
			for i := range w.cov {
				w.cov[i] = false
			}
			num := 0
			for _, s := range w.q {
				x, y := L.red(w.x[s], w.y[s])
				z := int(tileOf[s])*D + x*L.d + y
				if !w.cov[z] {
					w.cov[z] = true
					num++
				}
			}
			if num == N*D {
				cls = 3
				res.plane++
			}
			if num*res.den > res.num*N*D {
				res.num, res.den = num, N*D
				res.stTile = int(tileOf[s0])
				res.stH = A.bySz[T.n[res.stTile]][s0-base[res.stTile]]
			}
		}
		if cls > res.class {
			res.class = cls
		}
	}
	return res
}

// ---------- driver ----------
type item struct {
	path string
	k    int
}

func list(kmin, kmax int) []item {
	var out []item
	for k := kmin; k <= kmax; k++ {
		filepath.Walk(filepath.Join(catalogue, fmt.Sprintf("%02d", k)), func(p string, fi os.FileInfo, err error) error {
			if err == nil && strings.HasSuffix(p, ".tes") {
				out = append(out, item{filepath.ToSlash(p), k})
			}
			return nil
		})
	}
	return out
}
func parallel(n int, f func(i, worker int)) {
	var wg sync.WaitGroup
	ch := make(chan int, 256)
	for g := 0; g < 2; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := range ch {
				f(i, g)
			}
		}(g)
	}
	for i := 0; i < n; i++ {
		ch <- i
	}
	close(ch)
	wg.Wait()
}
func atoi(s string) int {
	v, err := strconv.Atoi(s)
	if err != nil {
		panic(err)
	}
	return v
}

func shapes(m uint32) string {
	var s []string
	for n := 3; n <= 12; n++ {
		if m>>uint(n)&1 == 1 {
			s = append(s, strconv.Itoa(n))
		}
	}
	return "{" + strings.Join(s, ",") + "}"
}

func rel(p string) string { return strings.TrimPrefix(p, catalogue+"/") }

func readAuthors(data string) []*Tiling {
	b, err := os.ReadFile(data + "/source_tilings.json")
	if err != nil {
		panic(err)
	}
	var m map[string][][][2]int
	if err := json.Unmarshal(b, &m); err != nil {
		panic(err)
	}
	var names []string
	for k := range m {
		names = append(names, k)
	}
	sort.Strings(names)
	var out []*Tiling
	for _, k := range names {
		T, err := buildAuthor(k, m[k])
		if err != nil {
			fmt.Println("SOURCE TILING FAILS:", k, err)
			continue
		}
		T.symmetry()
		out = append(out, T)
	}
	return out
}

func cmdBuild(kmin, kmax int) {
	t0 := time.Now()
	L := list(kmin, kmax)
	type rec struct {
		k, korb, tiles int
		canon          string
		mask           uint32
		err            error
	}
	R := make([]rec, len(L))
	parallel(len(L), func(i, _ int) {
		T, err := buildTes(L[i].path, L[i].k)
		if err != nil {
			R[i] = rec{k: L[i].k, err: err}
			return
		}
		T.symmetry()
		R[i] = rec{L[i].k, T.korb, len(T.n), T.canon, T.mask, nil}
	})
	seen := map[string]int{}
	cnt := map[int]int{}
	sh := map[string]map[int]int{}
	bad, dup, wrongk, maxT := 0, 0, 0, 0
	for i, r := range R {
		if r.err != nil {
			bad++
			if bad < 10 {
				fmt.Println("FAIL", rel(L[i].path), r.err)
			}
			continue
		}
		cnt[r.k]++
		if r.korb != r.k {
			wrongk++
			if wrongk < 20 {
				fmt.Println("k differs: vertex orbits", r.korb, rel(L[i].path))
			}
		}
		if j, ok := seen[r.canon]; ok {
			dup++
			if dup < 20 {
				fmt.Println("DUP", rel(L[i].path), rel(L[j].path))
			}
		}
		seen[r.canon] = i
		if r.tiles > maxT {
			maxT = r.tiles
		}
		s := shapes(r.mask)
		if sh[s] == nil {
			sh[s] = map[int]int{}
		}
		sh[s][r.k]++
	}
	fmt.Printf("files %d, failed %d, duplicates %d, wrong k %d, most tiles in a quotient %d\n", len(L), bad, dup, wrongk, maxT)
	for k := kmin; k <= kmax; k++ {
		fmt.Printf("k=%d: %d\n", k, cnt[k])
	}
	var ss []string
	for s := range sh {
		ss = append(ss, s)
	}
	sort.Strings(ss)
	for _, s := range ss {
		fmt.Printf("shapes %-12s", s)
		for k := kmin; k <= kmax; k++ {
			fmt.Printf(" %d", sh[s][k])
		}
		fmt.Println()
	}
	fmt.Println("time", time.Since(t0).Round(time.Second))
}

func cmdAuthors(data string) {
	Au := readAuthors(data)
	canon := map[string]string{}
	for _, it := range list(1, 4) {
		T, err := buildTes(it.path, it.k)
		if err != nil {
			panic(err)
		}
		T.symmetry()
		canon[T.canon] = strings.TrimPrefix(it.path, catalogue+"/")
	}
	fmt.Println("# tilings of the source:", len(Au))
	missing := map[string]bool{}
	for c, p := range canon {
		if p[:2] <= "03" {
			missing[c] = true
		}
	}
	seen := map[string]string{}
	for _, T := range Au {
		c, ok := canon[T.canon]
		note := ""
		if !ok {
			note = " NOT IN CATALOGUE k<=4"
		}
		if o, d := seen[T.canon]; d {
			note += " SAME TILING AS " + o
		}
		seen[T.canon] = T.name
		delete(missing, T.canon)
		if T.korb != T.k {
			note += fmt.Sprintf(" VERTEX ORBITS %d", T.korb)
		}
		fmt.Printf("map\t%s\t%s\t%s\n", T.name, c, note)
	}
	fmt.Println("# different tilings:", len(seen))
	for c := range missing {
		fmt.Println("# catalogue tiling with k <= 3 that is absent:", canon[c])
	}
	var w work
	names := []string{"none/bounded", "band", "hollow", "plane"}
	for _, S := range readSolids(data + "/source_solids.txt") {
		var c [4]int
		var pl []string
		for _, T := range Au {
			r := roll(T, S.automaton(T.mask), &w)
			c[r.class]++
			if r.class == 3 {
				pl = append(pl, T.name)
			}
			if r.class == 2 {
				fmt.Printf("hollowpair\t%s\t%s\t%d/%d\n", S.name, T.name, r.num, r.den)
			}
		}
		fmt.Printf("solid\t%s", S.name)
		for i, n := range names {
			fmt.Printf("\t%s=%d", n, c[i])
		}
		fmt.Printf("\t%s\n", strings.Join(pl, " | "))
	}
}

func cmdSweep(kmin, kmax int) {
	t0 := time.Now()
	So := readSolids("../solids/table1_faces.txt")
	L := list(kmin, kmax)
	type best struct {
		compat, hollow, band, plane int
		num, den                    int
		where                       string
		minPlaneK                   int
		planes                      []string
		byk                         map[int][2]int
	}
	B := make([]best, len(So))
	for i := range B {
		B[i].den = 1
		B[i].byk = map[int][2]int{}
	}
	var mu sync.Mutex
	var ws [2]work
	parallel(len(L), func(i, g int) {
		T, err := buildTes(L[i].path, L[i].k)
		if err != nil {
			panic(rel(L[i].path) + err.Error())
		}
		for si, S := range So {
			if T.mask&^S.mask != 0 {
				continue
			}
			r := roll(T, S.automaton(T.mask), &ws[g])
			mu.Lock()
			q := &B[si]
			q.compat++
			nm := strings.TrimPrefix(L[i].path, catalogue+"/")
			x := q.byk[T.k]
			x[0]++
			switch r.class {
			case 1:
				q.band++
			case 2:
				q.hollow++
			case 3:
				q.plane++
				x[1]++
				if q.minPlaneK == 0 || T.k < q.minPlaneK {
					q.minPlaneK = T.k
				}
				q.planes = append(q.planes, fmt.Sprintf("%s (%d tiles)", nm, len(T.n)))
			}
			q.byk[T.k] = x
			if r.num*q.den > q.num*r.den || (r.num*q.den == q.num*r.den && r.num > 0 && nm < q.where) {
				q.num, q.den, q.where = r.num, r.den, nm
			}
			mu.Unlock()
		}
	})
	f := os.Stdout
	fmt.Fprintf(f, "# k %d..%d, %d tilings, time %s\n", kmin, kmax, len(L), time.Since(t0).Round(time.Second))
	for si, S := range So {
		q := B[si]
		fmt.Fprintf(f, "solid\t%s\t%s\tcompatible=%d\tplane=%d\thollow=%d\tband=%d\tminPlaneK=%d\tbest=%d/%d=%.4f\t%s\tplanes_by_k=", S.name, shapes(S.mask), q.compat, q.plane, q.hollow, q.band, q.minPlaneK, q.num, q.den, float64(q.num)/float64(q.den), q.where)
		for k := kmin; k <= kmax; k++ {
			fmt.Fprintf(f, "%d:%d/%d ", k, q.byk[k][1], q.byk[k][0])
		}
		fmt.Fprintln(f)
	}
	for si, S := range So {
		sort.Strings(B[si].planes)
		for i, p := range B[si].planes {
			if i < 400 {
				fmt.Fprintf(f, "plane\t%s\t%s\n", S.name, p)
			}
		}
	}
	fmt.Println("done", time.Since(t0).Round(time.Second))
}

func main() {
	a := os.Args[1:]
	catalogue = strings.TrimSuffix(filepath.ToSlash(filepath.Clean(a[1])), "/")
	raw = a[len(a)-1] == "raw"
	switch a[0] {
	case "build":
		cmdBuild(atoi(a[2]), atoi(a[3]))
	case "source":
		cmdAuthors(a[2])
	case "sweep":
		cmdSweep(atoi(a[2]), atoi(a[3]))
	}
}
