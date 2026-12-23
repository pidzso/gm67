package main

import (
	"encoding/json"
	"os"
)

type Solid struct {
	name string
	n    []int
	// across[f][i] = (face, edge) in the inside (seen from above, through the solid) counterclockwise numbering
	ac [][][2]int
}

func mkSolid(name string, F [][]int) *Solid {
	S := &Solid{name: name}
	type dt struct{ a, b int }
	m := map[dt][2]int{}
	G := make([][]int, len(F))
	for f, c := range F {
		n := len(c)
		S.n = append(S.n, n)
		for i := range c {
			G[f] = append(G[f], c[n-1-i])
		}
		for i := range c {
			k := dt{G[f][i], G[f][(i+1)%n]}
			if _, ok := m[k]; ok {
				panic("dart " + name)
			}
			m[k] = [2]int{f, i}
		}
	}
	S.ac = make([][][2]int, len(F))
	for f := range G {
		n := len(G[f])
		for i := range G[f] {
			x, ok := m[dt{G[f][(i+1)%n], G[f][i]}]
			if !ok {
				panic("open " + name)
			}
			S.ac[f] = append(S.ac[f], x)
		}
	}
	return S
}
func loadSolids(fn string) map[string]*Solid {
	b, err := os.ReadFile(fn)
	if err != nil {
		panic(err)
	}
	var d map[string][][]int
	if err := json.Unmarshal(b, &d); err != nil {
		panic(err)
	}
	r := map[string]*Solid{}
	for k, F := range d {
		r[k] = mkSolid(k, F)
	}
	return r
}

// 2-d integer lattice M in hermite form: (a,b),(0,d)
type M2 struct{ a, b, d int64 }

func (m *M2) add(x, y int64) {
	for x != 0 {
		if m.a == 0 {
			m.a, m.b = x, y
			x, y = 0, 0
			if m.a < 0 {
				m.a, m.b = -m.a, -m.b
			}
			break
		}
		q := fdiv(x, m.a)
		x -= q * m.a
		y -= q * m.b
		if x != 0 {
			m.a, x = x, m.a
			m.b, y = y, m.b
		}
	}
	if y < 0 {
		y = -y
	}
	for y != 0 {
		m.d, y = y, m.d%y
	}
	if m.d != 0 && m.a != 0 {
		m.b -= fdiv(m.b, m.d) * m.d
	}
}
func (m *M2) red(x, y int64) [2]int64 {
	if m.a != 0 {
		q := fdiv(x, m.a)
		x -= q * m.a
		y -= q * m.b
	}
	if m.d != 0 {
		y -= fdiv(y, m.d) * m.d
	}
	return [2]int64{x, y}
}
func (m *M2) rank() int {
	r := 0
	if m.a != 0 {
		r++
	}
	if m.d != 0 {
		r++
	}
	return r
}

type Res struct {
	rank     int   // best rank
	plane    bool  // plane roller
	num, den int64 // best coverage among rank-2 components
	comps    int   // components with at least one state
	pc       int   // components that are plane rollers
	maxT     int   // tiles in the largest finite component
	miss     []int // for the best rank-2 component, tiles (orbits) not fully reached
}

// all components of the rolling graph of S on T
func roll(S *Solid, T *Torus) Res {
	base := make([]int, len(T.n)+1)
	nf := len(S.n)
	for t := range T.n {
		base[t+1] = base[t] + nf*T.n[t]
	}
	N := base[len(T.n)]
	seen := make([]bool, N)
	pot := make([][2]int64, N)
	var R Res
	R.den = 1
	type st struct{ t, f, r int }
	for t0 := range T.n {
		for f0 := 0; f0 < nf; f0++ {
			if S.n[f0] != T.n[t0] {
				continue
			}
			for r0 := 0; r0 < T.n[t0]; r0++ {
				id0 := base[t0] + f0*T.n[t0] + r0
				if seen[id0] {
					continue
				}
				seen[id0] = true
				pot[id0] = [2]int64{0, 0}
				q := []st{{t0, f0, r0}}
				var m M2
				for h := 0; h < len(q); h++ {
					s := q[h]
					n := T.n[s.t]
					p := pot[base[s.t]+s.f*n+s.r]
					for j := 0; j < n; j++ {
						x := T.nb[s.t][j]
						g := S.ac[s.f][(j+s.r)%n]
						n2 := T.n[x.t]
						if S.n[g[0]] != n2 {
							continue
						}
						r2 := ((g[1]-x.j)%n2 + n2) % n2
						id := base[x.t] + g[0]*n2 + r2
						np := [2]int64{p[0] + x.o[0], p[1] + x.o[1]}
						if !seen[id] {
							seen[id] = true
							pot[id] = np
							q = append(q, st{x.t, g[0], r2})
						} else {
							dx, dy := np[0]-pot[id][0], np[1]-pot[id][1]
							if dx != 0 || dy != 0 {
								m.add(dx, dy)
							}
						}
					}
				}
				R.comps++
				rk := m.rank()
				if rk > R.rank {
					R.rank = rk
				}
				if rk == 1 {
					continue
				}
				type tk struct {
					t int
					c [2]int64
				}
				set := map[tk]bool{}
				cnt := make([]int64, len(T.n))
				for _, s := range q {
					p := pot[base[s.t]+s.f*T.n[s.t]+s.r]
					k := tk{s.t, m.red(p[0], p[1])}
					if !set[k] {
						set[k] = true
						cnt[s.t]++
					}
				}
				if rk == 0 {
					if len(set) > R.maxT {
						R.maxT = len(set)
					}
					continue
				}
				idx := m.a * m.d
				tot := idx * int64(len(T.n))
				if int64(len(set))*R.den > R.num*tot {
					R.num, R.den = int64(len(set)), tot
					R.miss = nil
					for t, c := range cnt {
						if c != idx {
							R.miss = append(R.miss, t)
						}
					}
				}
				if int64(len(set)) == tot {
					R.plane = true
					R.pc++
				}
			}
		}
	}
	return R
}
