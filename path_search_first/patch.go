package main

import (
	"fmt"
	"math"
	"time"
)

type Search struct {
	w           *World
	S           []*Solid
	lim         int // states allowed with one exit
	idx         int // 0 = no index rule
	maxrow      int // longest row of squares allowed, 0 = any
	rad         float64
	max         int
	nodes, left int
	far         float64
	ntiles      int
	seen        []int32
	stamp       int32
	comp        []int8
	stop        bool
	weak        bool
}

func (q *Search) tilesOK() bool {
	w := q.w
	if !q.rows() {
		return false
	}
	// open edges: which sizes fit
	fit := make([][4][5]bool, len(w.T))
	for t := range w.T {
		n := w.T[t].n
		for i := 0; i < n; i++ {
			if b, _ := w.across(t, i); b < 0 {
				d := (w.T[t].d + i*(12/n) + 6) % 12
				for sz := 3; sz <= 4; sz++ {
					m := w.mark()
					if w.place(sz, w.T[t].v[(i+1)%n], d) {
						fit[t][i][sz] = true
						w.undo(m)
					}
				}
			}
		}
	}
	ok := make([]bool, len(w.T))
	type st struct{ t, s int }
	for _, S := range q.S {
		need := len(w.T) * S.ns
		if len(q.seen) < need {
			q.seen = make([]int32, need)
			q.stamp = 0
		}
		q.stamp++
		for t := range w.T {
			if ok[t] {
				continue
			}
			for _, s0 := range S.reps[w.T[t].n] {
				if q.seen[t*S.ns+s0] == q.stamp {
					continue
				}
				Q := []st{{t, s0}}
				q.seen[t*S.ns+s0] = q.stamp
				ex, good := 0, true
				for h := 0; h < len(Q); h++ {
					x := Q[h]
					if q.idx > 0 && S.kind[S.of[x.s].f] == 'E' {
						c, end := S.index(w, x.t, x.s, q.idx+1)
						if c > q.idx || end && c != q.idx {
							good = false
						}
					}
					for i := 0; i < w.T[x.t].n; i++ {
						r, b, s, m := S.roll(w, x.t, x.s, i)
						if r == 2 && m <= 4 && fit[x.t][i][m] {
							ex++
						}
						if r == 1 && q.seen[b*S.ns+s] != q.stamp {
							q.seen[b*S.ns+s] = q.stamp
							Q = append(Q, st{b, s})
						}
					}
				}
				if good && (ex >= 2 || ex == 1 && (len(Q) <= q.lim || q.weak)) {
					for _, x := range Q {
						ok[x.t] = true
					}
				}
			}
		}
	}
	for t := range ok {
		if !ok[t] {
			return false
		}
	}
	return true
}
func (q *Search) rec(v int) {
	if q.stop {
		return
	}
	w := q.w
	if v < 0 || w.V[v].free == 0 {
		q.nodes++
		if q.nodes > q.max {
			q.stop = true
			return
		}
		if len(w.T) > q.ntiles {
			q.ntiles = len(w.T)
		}
		if !q.tilesOK() {
			return
		}
		best := math.Inf(1)
		v = -1
		for i := range w.V {
			if w.V[i].free > 0 {
				x, y := w.V[i].p.xy()
				if r := x*x + y*y; r < best-1e-9 {
					best = r
					v = i
				}
			}
		}
		best = math.Sqrt(best)
		if best > q.far {
			q.far = best
		}
		if best > q.rad {
			q.left++
			return
		}
	}
	g := w.V[v].gap()
	for n := 3; n <= 4; n++ {
		m := w.mark()
		if w.place(n, v, g) {
			q.rec(v)
			w.undo(m)
		}
	}
}
func patch(names []string, lim, idx, maxrow int, rad float64, max int, weak bool) {
	t0 := time.Now()
	q := &Search{w: newWorld(nil), lim: lim, idx: idx, maxrow: maxrow, rad: rad, max: max, weak: weak}
	for _, n := range names {
		q.S = append(q.S, load(n))
	}
	o := q.w.vert(Pt{})
	d := 0
	for _, n := range []int{3, 3, 4, 3, 4} {
		if !q.w.place(n, o, d) {
			panic("seed")
		}
		d += n - 1
	}
	q.rec(-1)
	fmt.Printf("patch %v lim %d idx %d maxrow %d weak %v rad %.1f: nodes %d survivors %d stopped %v farthest %.3f most tiles %d  %.1fs\n",
		names, lim, idx, maxrow, weak, rad, q.nodes, q.left, q.stop, q.far, q.ntiles, time.Since(t0).Seconds())
}

func (q *Search) rows() bool {
	w := q.w
	if q.maxrow > 0 {
		for t := range w.T {
			if w.T[t].n == 4 {
				for i := 0; i < 4; i++ {
					c, a, e := 1, t, i
					for {
						b, j := w.across(a, e)
						if b < 0 || w.T[b].n != 4 {
							break
						}
						c++
						if c > q.maxrow {
							return false
						}
						a, e = b, (j+2)%4
					}
				}
			}
		}
	}
	return true
}
