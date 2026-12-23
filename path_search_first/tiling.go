package main

import "math"

// points in Z[z], z=exp(2 pi i/12), basis 1,z,z^2,z^3, z^4=z^2-1; exact integers
type Pt [4]int

var dirs [12]Pt

func init() {
	dirs[0] = Pt{1, 0, 0, 0}
	for d := 1; d < 12; d++ {
		p := dirs[d-1]
		dirs[d] = Pt{-p[3], p[0], p[1] + p[3], p[2]}
	}
}
func add(a, b Pt) Pt { return Pt{a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]} }
func (p Pt) xy() (float64, float64) {
	s := math.Sqrt(3) / 2
	return float64(p[0]) + s*float64(p[1]) + .5*float64(p[2]), .5*float64(p[1]) + s*float64(p[2]) + float64(p[3])
}

type Tile struct {
	n int
	d int    // direction of edge 0; edge i has direction d + i*(12/n)
	v [4]int // vertex indices
}
type Vert struct {
	p    Pt
	at   [12]int // tile covering the sector [k,k+1)*30 degrees, -1 free
	free int
}
type World struct {
	V     []Vert
	id    map[Pt]int
	T     []Tile
	canon func(Pt) Pt
}

func newWorld(c func(Pt) Pt) *World { return &World{id: map[Pt]int{}, canon: c} }
func (w *World) vert(p Pt) int {
	if w.canon != nil {
		p = w.canon(p)
	}
	if i, ok := w.id[p]; ok {
		return i
	}
	i := len(w.V)
	v := Vert{p: p, free: 12}
	for k := range v.at {
		v.at[k] = -1
	}
	w.V = append(w.V, v)
	w.id[p] = i
	return i
}

type mark struct{ nv, nt int }

func (w *World) mark() mark { return mark{len(w.V), len(w.T)} }
func (w *World) undo(m mark) {
	for len(w.T) > m.nt {
		w.clear(len(w.T)-1, len(w.T[len(w.T)-1].v))
		w.T = w.T[:len(w.T)-1]
	}
	for len(w.V) > m.nv {
		delete(w.id, w.V[len(w.V)-1].p)
		w.V = w.V[:len(w.V)-1]
	}
}
func (w *World) clear(t, _ int) {
	T := &w.T[t]
	for i := 0; i < T.n; i++ {
		V := &w.V[T.v[i]]
		for k := range V.at {
			if V.at[k] == t {
				V.at[k] = -1
				V.free++
			}
		}
	}
}

// place an n-gon with first edge from vertex v in direction d, interior on the left. false (and undone) on conflict
func (w *World) place(n, v, d int) bool {
	m := w.mark()
	t := len(w.T)
	T := Tile{n: n, d: d}
	p := w.V[v].p
	st, ang := 12/n, 2
	if n == 4 {
		ang = 3
	}
	for i := 0; i < n; i++ {
		T.v[i] = w.vert(p)
		p = add(p, dirs[(d+i*st)%12])
	}
	w.T = append(w.T, T)
	if sepRule { // two vertices of a tiling by unit triangles and squares are at distance >= 1; squared distance = p + q sqrt3/2 decided in integers
		for a := m.nv; a < len(w.V); a++ {
			for b := 0; b < a; b++ {
				if tooClose(w.V[a].p, w.V[b].p) {
					w.undo(m)
					return false
				}
			}
		}
	}
	for i := 0; i < n; i++ {
		V := &w.V[T.v[i]]
		for a := 0; a < ang; a++ {
			k := (d + i*st + a) % 12
			if V.at[k] != -1 {
				w.undo(m)
				return false
			}
			V.at[k] = t
			V.free--
		}
	}
	for i := 0; i < n; i++ {
		V := &w.V[T.v[i]]
		for k := 0; k < 12; k++ {
			if V.at[k] == -1 && V.at[(k+11)%12] != -1 && V.at[(k+1)%12] != -1 {
				w.undo(m)
				return false
			}
		}
	}
	return true
}

// tile across edge i of t and the index of the common edge there; -1 if open
func (w *World) across(t, i int) (int, int) {
	T := &w.T[t]
	st := 12 / T.n
	d := (T.d + i*st) % 12
	b := w.V[T.v[i]].at[(d+11)%12]
	if b < 0 {
		return -1, 0
	}
	B := &w.T[b]
	e := (d + 6 - B.d + 24) % 12
	return b, e / (12 / B.n)
}

// free arc start at a vertex
func (V *Vert) gap() int {
	for k := 0; k < 12; k++ {
		if V.at[k] == -1 && V.at[(k+11)%12] != -1 {
			return k
		}
	}
	return 0
}

var sepRule bool

// |a-b|^2 < 1 exactly: for d=(x,y,z,t), |d|^2 = x^2+y^2+z^2+t^2 + xz + yt + sqrt3 (xy+yz+zt)
func tooClose(a, b Pt) bool {
	x, y, z, t := a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3]
	p := x*x + y*y + z*z + t*t + x*z + y*t - 1
	q := x*y + y*z + z*t
	// p + q sqrt3 < 0
	if p >= 0 && q >= 0 {
		return false
	}
	if p <= 0 && q <= 0 {
		return p < 0 || q < 0
	}
	if p < 0 {
		return p*p > 3*q*q
	}
	return 3*q*q > p*p
}
