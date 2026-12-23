package main

import (
	"encoding/json"
	"os"
)

type Solid struct {
	name string
	F    [][][2]int
	kind []byte // E,T,D (under E),d (under T),U,R,'5'...
	off  []int  // state offset
	ns   int
	of   []struct{ f, r int }
	reps [5][]int // state representatives (local ids) by tile size
}

func load(nm string) *Solid {
	b, e := os.ReadFile("../solids/solids_paths.json")
	if e != nil {
		panic(e)
	}
	var m map[string][][][2]int
	if e = json.Unmarshal(b, &m); e != nil {
		panic(e)
	}
	S := &Solid{name: nm, F: m[nm]}
	if S.F == nil {
		panic(nm)
	}
	S.kind = make([]byte, len(S.F))
	n := func(i int) int { return len(S.F[i]) }
	for i := range S.F { // E: square with a pentagon beside it, or with 2 opposite triangle neighbours touching >=2 squares
		S.kind[i] = '.'
		if n(i) == 4 {
			for _, g := range S.F[i] {
				if n(g[0]) == 5 && n(S.F[i][0][0])+n(S.F[i][1][0])+n(S.F[i][2][0])+n(S.F[i][3][0]) < 16 {
					S.kind[i] = 'E'
				}
			}
		}
	}
	for i := range S.F {
		if n(i) == 3 {
			c := 0
			for _, g := range S.F[i] {
				if S.kind[g[0]] == 'E' {
					c++
				}
			}
			if c == 2 {
				S.kind[i] = 'T'
			}
		}
	}
	for i := range S.F {
		if S.kind[i] == '.' {
			for _, g := range S.F[i] {
				if S.kind[g[0]] == 'E' && n(i) < 5 {
					S.kind[i] = 'D'
				} else if S.kind[g[0]] == 'T' {
					S.kind[i] = 'd'
				}
			}
		}
	}
	for i := range S.F {
		S.off = append(S.off, S.ns)
		if n(i) <= 4 {
			for r := 0; r < n(i); r++ {
				S.of = append(S.of, struct{ f, r int }{i, r})
			}
			S.ns += n(i)
		}
	}
	// orbits of states (face, rotation) under orientation preserving automorphisms of the solid
	seen := map[[2]int]bool{}
	for i := range S.F {
		if n(i) > 4 || seen[[2]int{i, 0}] {
			continue
		}
		for g := range S.F {
			for r := 0; r < n(g); r++ {
				if n(g) == n(i) && S.auto(i, g, r) {
					seen[[2]int{g, 0}] = true
				}
			}
		}
		for r := 0; r < n(i); r++ {
			S.reps[n(i)] = append(S.reps[n(i)], S.off[i]+r)
		}
	}
	return S
}
func (S *Solid) auto(i, g, r int) bool {
	m := map[int][2]int{i: {g, r}}
	st := []int{i}
	for len(st) > 0 {
		f := st[len(st)-1]
		st = st[:len(st)-1]
		q := m[f]
		n := len(S.F[f])
		for k := 0; k < n; k++ {
			a := S.F[f][k]
			b := S.F[q[0]][(k+q[1])%n]
			na := len(S.F[a[0]])
			if na != len(S.F[b[0]]) {
				return false
			}
			t := [2]int{b[0], ((b[1]-a[1])%na + na) % na}
			if o, ok := m[a[0]]; ok {
				if o != t {
					return false
				}
			} else {
				m[a[0]] = t
				st = append(st, a[0])
			}
		}
	}
	return true
}

// roll state (t, local s) over tile edge i. res: 0 blocked, 1 ok, 2 open edge (size sz wanted)
func (S *Solid) roll(w *World, t, s, i int) (int, int, int, int) {
	q := S.of[s]
	n := len(S.F[q.f])
	g := S.F[q.f][(q.r+i)%n]
	m := len(S.F[g[0]])
	b, j := w.across(t, i)
	if b < 0 {
		return 2, 0, 0, m
	}
	if w.T[b].n != m {
		return 0, 0, 0, 0
	}
	return 1, b, S.off[g[0]] + ((g[1]-j)%m+m)%m, m
}

// index of an E state: number of squares in the up direction; ended tells whether the end was seen
func (S *Solid) index(w *World, t, s, cap int) (int, bool) {
	q := S.of[s]
	for i := 0; i < 4; i++ {
		if len(S.F[S.F[q.f][(q.r+i)%4][0]]) == 5 {
			c := 1
			for c <= cap {
				b, j := w.across(t, i)
				if b < 0 {
					return c, false
				}
				if w.T[b].n == 3 {
					return c, true
				}
				c++
				t, i = b, (j+2)%4
			}
			return c, false
		}
	}
	panic("no up")
}
