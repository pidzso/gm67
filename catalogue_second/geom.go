package main

import "math/big"

// Z[zeta24], basis 1..zeta^7, zeta^8 = zeta^4-1
type Z [8]int64

var U [24]Z

func init() {
	var x Z
	x[0] = 1
	for d := 0; d < 24; d++ {
		U[d] = x
		var y Z
		for i := 0; i < 7; i++ {
			y[i+1] = x[i]
		}
		y[4] += x[7]
		y[0] -= x[7]
		x = y
	}
	if x != U[0] {
		panic("zeta")
	}
}
func (a Z) add(b Z) Z {
	for i := range a {
		a[i] += b[i]
	}
	return a
}
func (a Z) sub(b Z) Z {
	for i := range a {
		a[i] -= b[i]
	}
	return a
}
func (a Z) mul(b Z) Z {
	var c Z
	for i := range a {
		if a[i] == 0 {
			continue
		}
		for j := range b {
			if b[j] == 0 {
				continue
			}
			for k, u := range U[(i+j)%24] {
				c[k] += a[i] * b[j] * u
			}
		}
	}
	return c
}
func (a Z) conj() Z {
	var c Z
	for i := range a {
		for k, u := range U[(24-i)%24] {
			c[k] += a[i] * u
		}
	}
	return c
}

// 2i * cross(a,b)
func cross(a, b Z) Z { p := a.conj().mul(b); return p.sub(p.conj()) }

// integer lattice in Z^8 of rank<=2 (kept in echelon form)
type Lat struct {
	b   []Z
	piv []int
}

func fdiv(a, b int64) int64 {
	q := a / b
	if a%b != 0 && (a < 0) != (b < 0) {
		q--
	}
	return q
}
func lead(v Z) int {
	for i := range v {
		if v[i] != 0 {
			return i
		}
	}
	return 8
}
func (l *Lat) insert(v Z) bool {
	ch := false
	for {
		p := lead(v)
		if p == 8 {
			return ch
		}
		k := 0
		for k < len(l.b) && l.piv[k] < p {
			k++
		}
		if k == len(l.b) || l.piv[k] > p {
			if v[p] < 0 {
				v = Z{}.sub(v)
			}
			l.b = append(l.b, Z{})
			l.piv = append(l.piv, 0)
			copy(l.b[k+1:], l.b[k:])
			copy(l.piv[k+1:], l.piv[k:])
			l.b[k] = v
			l.piv[k] = p
			return true
		}
		w := l.b[k]
		// gcd step
		for v[p] != 0 {
			q := fdiv(w[p], v[p])
			for i := range w {
				w[i] -= q * v[i]
			}
			v, w = w, v
			if v[p] == 0 {
				break
			}
		}
		if w[p] < 0 {
			w = Z{}.sub(w)
		}
		if w != l.b[k] {
			l.b[k] = w
			ch = true
		}
	}
}

// canonical representative and coefficients
func (l *Lat) reduce(v Z) (Z, [2]int64) {
	var c [2]int64
	for k, b := range l.b {
		q := fdiv(v[l.piv[k]], b[l.piv[k]])
		for i := range v {
			v[i] -= q * b[i]
		}
		c[k] = q
	}
	return v, c
}

type Torus struct {
	name string
	n    []int
	pos  []Z
	dir  []int
	L    Lat
	// neighbour of tile t over slot j: tile, slot, lattice offset
	nb [][]Nb
}
type Nb struct {
	t, j int
	o    [2]int64
}

func (T *Torus) vert(t, j int) (Z, int) {
	p := T.pos[t]
	d := T.dir[t]
	st := 24 / T.n[t]
	for i := 0; i < j; i++ {
		p = p.add(U[(d+i*st)%24])
	}
	return p, (d + j*st) % 24
}

// build adjacency and verify exactly that this is an edge-to-edge tiling of the torus C/L
func (T *Torus) verify() string {
	if len(T.L.b) != 2 {
		return "lattice rank"
	}
	type key struct {
		p Z
		d int
	}
	type val struct {
		t, j int
		c    [2]int64
	}
	m := map[key]val{}
	ang := map[Z]int{}
	var area Z
	for t := range T.n {
		var v0 Z
		for j := 0; j < T.n[t]; j++ {
			p, d := T.vert(t, j)
			if j == 0 {
				v0 = p
			}
			q := p.add(U[d])
			area = area.add(cross(p.sub(v0), q.sub(v0)))
			r, c := T.L.reduce(p)
			k := key{r, d}
			if _, ok := m[k]; ok {
				return "edge used twice"
			}
			m[k] = val{t, j, c}
			ang[r] += 12 - 24/T.n[t]
		}
	}
	for _, a := range ang {
		if a != 24 {
			return "angle sum"
		}
	}
	T.nb = make([][]Nb, len(T.n))
	for t := range T.n {
		T.nb[t] = make([]Nb, T.n[t])
		for j := range T.nb[t] {
			p, d := T.vert(t, j)
			q := p.add(U[d])
			r, c := T.L.reduce(q)
			w, ok := m[key{r, (d + 12) % 24}]
			if !ok {
				return "open edge"
			}
			T.nb[t][j] = Nb{w.t, w.j, [2]int64{c[0] - w.c[0], c[1] - w.c[1]}}
		}
	}
	det := cross(T.L.b[0], T.L.b[1])
	det = det.add(det)
	// area holds 2i*2*area ; det*2 = 2i*2*covolume
	if area != det && area != (Z{}).sub(det) {
		return "area"
	}
	seen := make([]bool, len(T.n))
	q := []int{0}
	seen[0] = true
	for len(q) > 0 {
		t := q[0]
		q = q[1:]
		for _, x := range T.nb[t] {
			if !seen[x.t] {
				seen[x.t] = true
				q = append(q, x.t)
			}
		}
	}
	for _, s := range seen {
		if !s {
			return "not connected"
		}
	}
	return ""
}
func (T *Torus) mirror() *Torus {
	M := &Torus{name: T.name + " mirrored", n: T.n}
	for t := range T.n {
		// reflect; clockwise becomes counterclockwise: start at old vertex 1 going to vertex 0
		p, _ := T.vert(t, 1)
		M.pos = append(M.pos, p.conj())
		M.dir = append(M.dir, (24+12-T.dir[t])%24)
	}
	for _, b := range T.L.b {
		M.L.insert(b.conj())
	}
	return M
}

var _ = big.NewInt
