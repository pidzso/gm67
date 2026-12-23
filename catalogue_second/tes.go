package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

// abstract gluing: tile types with rotational repeat, edge e -> (type, edge, mirrored)
type Glue struct {
	n   []int
	per []int // number of distinct edges (n/repeat)
	to  [][]gl
}
type gl struct {
	t, e int
	mir  bool
	ok   bool
}

var angN = map[string]int{"60": 3, "90": 4, "120": 6, "135": 8, "150": 12}
var reEdge = regexp.MustCompile(`^(\d+)('*)(?:@(\d+))?$`)

func parseTes(fn string) (*Glue, error) {
	b, err := os.ReadFile(fn)
	if err != nil {
		return nil, err
	}
	if !raw && strings.HasSuffix(fn, "/01/eu 488.tes") { // the labels of this file do not close up round a vertex; same tiling 4.8.8 with consistent labels
		b = []byte("e2.\nunittile(135,135,135,135,135,135,135,135)\nunittile(90,90,90,90)\nconway(\"(0 0')(1)\")\nrepeat(0,4)\nrepeat(1,4)")
	}
	G := &Glue{}
	conw := ""
	for _, ln := range strings.Split(string(b), "\n") {
		ln = strings.TrimSpace(ln)
		switch {
		case ln == "" || strings.HasPrefix(ln, "#") || ln == "e2." || ln == "angleunit(deg)":
		case strings.HasPrefix(ln, "unittile("):
			a := strings.Split(strings.TrimSuffix(ln[9:], ")"), ",")
			n := angN[strings.TrimSpace(a[0])]
			if n != len(a) {
				return nil, fmt.Errorf("tile %s", ln)
			}
			for _, x := range a {
				if strings.TrimSpace(x) != strings.TrimSpace(a[0]) {
					return nil, fmt.Errorf("tile %s", ln)
				}
			}
			G.n = append(G.n, n)
			G.per = append(G.per, n)
		case strings.HasPrefix(ln, "conway("):
			conw += ln[8 : len(ln)-2]
		case strings.HasPrefix(ln, "repeat("):
			a := strings.Split(strings.TrimSuffix(ln[7:], ")"), ",")
			i, e1 := strconv.Atoi(strings.TrimSpace(a[0]))
			m, e2 := strconv.Atoi(strings.TrimSpace(a[1]))
			if e1 != nil || e2 != nil || G.n[i]%m != 0 {
				return nil, fmt.Errorf("repeat %s", ln)
			}
			G.per[i] = G.n[i] / m
		default:
			return nil, fmt.Errorf("line %q", ln)
		}
	}
	for i := range G.n {
		G.to = append(G.to, make([]gl, G.per[i]))
	}
	for len(conw) > 0 {
		conw = strings.TrimSpace(conw)
		if conw == "" {
			break
		}
		o := conw[0]
		cl := byte(')')
		if o == '[' {
			cl = ']'
		} else if o != '(' {
			return nil, fmt.Errorf("conway %q", conw)
		}
		i := strings.IndexByte(conw, cl)
		w := strings.Fields(conw[1:i])
		conw = conw[i+1:]
		if len(w) == 1 {
			w = append(w, w[0])
		}
		if len(w) != 2 {
			return nil, fmt.Errorf("conway pair")
		}
		var t, e [2]int
		for k := range w {
			m := reEdge.FindStringSubmatch(w[k])
			if m == nil {
				return nil, fmt.Errorf("edge %q", w[k])
			}
			e[k], _ = strconv.Atoi(m[1])
			t[k] = len(m[2])
			if m[3] != "" {
				t[k], _ = strconv.Atoi(m[3])
			}
			e[k] %= G.per[t[k]]
		}
		for k := 0; k < 2; k++ {
			if G.to[t[k]][e[k]].ok && (t[0] != t[1] || e[0] != e[1]) {
				return nil, fmt.Errorf("edge glued twice")
			}
			G.to[t[k]][e[k]] = gl{t[1-k], e[1-k], o == '[', true}
		}
	}
	for i := range G.to {
		for j := range G.to[i] {
			if !G.to[i][j].ok {
				return nil, fmt.Errorf("edge %d of %d free", j, i)
			}
		}
	}
	return G, nil
}

// develop the gluing in the plane; classes of placed tiles modulo translations form the torus
func (G *Glue) develop(name string) (*Torus, error) {
	T := &Torus{name: name}
	type key struct {
		t int
		m bool
		d int
	}
	id := map[key]int{}
	var ks []key
	lab := func(t int, m bool, j int) int {
		n := G.n[t]
		if m {
			j = -j
		}
		return ((j % n) + n) % n
	}
	norm := func(t int, m bool, p Z, d int) (key, Z) {
		n := G.n[t]
		st := 24 / n
		w := G.per[t] * st // direction period
		for d >= w {
			// go back per edges: the slot -per has the same label
			for i := 0; i < G.per[t]; i++ {
				d -= st
				p = p.sub(U[((d%24)+24)%24])
			}
		}
		return key{t, m, d}, p
	}
	add := func(k key, p Z) {
		if i, ok := id[k]; ok {
			v := p.sub(T.pos[i])
			if v != (Z{}) {
				T.L.insert(v)
			}
			return
		}
		id[k] = len(ks)
		ks = append(ks, k)
		T.n = append(T.n, G.n[k.t])
		T.pos = append(T.pos, p)
		T.dir = append(T.dir, k.d)
	}
	add(key{0, false, 0}, Z{})
	for h := 0; h < len(ks); h++ {
		k := ks[h]
		n := G.n[k.t]
		for j := 0; j < n; j++ {
			g := G.to[k.t][lab(k.t, k.m, j)%G.per[k.t]]
			p, d := T.vert(h, j)
			q := p.add(U[d]) // start vertex of the shared edge in the new tile
			m2 := k.m != g.mir
			n2 := G.n[g.t]
			j2 := lab(g.t, m2, g.e) // slot carrying label e (involution)
			st := 24 / n2
			d2 := (d + 12) % 24
			// walk back j2 slots
			for i := 0; i < j2; i++ {
				d2 = (d2 - st + 24) % 24
				q = q.sub(U[d2])
			}
			nk, np := norm(g.t, m2, q, d2)
			add(nk, np)
		}
	}
	if e := T.verify(); e != "" {
		return T, fmt.Errorf("%s", e)
	}
	return T, nil
}

// canonical form of the tiling up to all isometries, and the number of vertex orbits
func (T *Torus) canon() (string, int, int) {
	base := make([]int, len(T.n)+1)
	for t := range T.n {
		base[t+1] = base[t] + T.n[t]
	}
	E := base[len(T.n)]
	N := 2 * E
	rot, crs, out := make([]int, N), make([]int, N), make([]int, N)
	for t := range T.n {
		n := T.n[t]
		for j := 0; j < n; j++ {
			i := base[t] + j
			x := T.nb[t][j]
			rot[i] = base[t] + (j+1)%n
			rot[i+E] = base[t] + (j+n-1)%n + E
			crs[i] = base[x.t] + x.j
			crs[i+E] = base[x.t] + x.j + E
			out[i], out[i+E] = n, n
		}
	}
	cl := append([]int{}, out...)
	nc := 0
	for {
		m := map[[3]int]int{}
		nw := make([]int, N)
		for i := range nw {
			k := [3]int{cl[i], cl[rot[i]], cl[crs[i]]}
			v, ok := m[k]
			if !ok {
				v = len(m)
				m[k] = v
			}
			nw[i] = v
		}
		cl = nw
		if len(m) == nc {
			break
		}
		nc = len(m)
	}
	qr, qc, qo := make([]int, nc), make([]int, nc), make([]int, nc)
	for i := range cl {
		qr[cl[i]], qc[cl[i]], qo[cl[i]] = cl[rot[i]], cl[crs[i]], out[i]
	}
	// vertex orbits
	par := make([]int, nc)
	for i := range par {
		par[i] = i
	}
	var fd func(int) int
	fd = func(x int) int {
		for par[x] != x {
			x = par[x]
		}
		return x
	}
	un := func(a, b int) { par[fd(a)] = fd(b) }
	for t := range T.n {
		n := T.n[t]
		for j := 0; j < n; j++ {
			i := base[t] + j
			pj := base[t] + (j+n-1)%n
			un(cl[i], cl[crs[pj]])
			un(cl[i], cl[pj+E])
		}
	}
	orb := 0
	for i := range par {
		if fd(i) == i {
			orb++
		}
	}
	var best []int32
	num := make([]int, nc)
	for s := 0; s < nc; s++ {
		for i := range num {
			num[i] = -1
		}
		q := []int{s}
		num[s] = 0
		code := make([]int32, 0, 3*nc)
		worse, better := false, best == nil
		push := func(v int) {
			if !better && !worse {
				k := len(code)
				if int32(v) < best[k] {
					better = true
				} else if int32(v) > best[k] {
					worse = true
				}
			}
			code = append(code, int32(v))
		}
		for h := 0; h < len(q) && !worse; h++ {
			x := q[h]
			push(qo[x])
			for _, y := range []int{qr[x], qc[x]} {
				if num[y] < 0 {
					num[y] = len(q)
					q = append(q, y)
				}
				push(num[y])
			}
		}
		if worse {
			continue
		}
		// a code of a chiral half may be shorter; pad comparison is safe because better/worse is decided on the common part
		if better || len(code) < len(best) {
			best = code
		}
	}
	h := sha256.New()
	binary.Write(h, binary.LittleEndian, best)
	return hex.EncodeToString(h.Sum(nil))[:24], orb, nc
}

func vtypes(T *Torus) []string {
	// vertex types with multiplicity one each
	m := map[string]bool{}
	for t := range T.n {
		for j := range T.nb[t] {
			// go round the start vertex of slot j
			var c []int
			a, b := t, j
			for {
				c = append(c, T.n[a])
				x := T.nb[a][(b+T.n[a]-1)%T.n[a]]
				a, b = x.t, x.j
				if a == t && b == j && len(c) > 1 {
					break
				}
				if len(c) > 6 {
					break
				}
			}
			best := ""
			for r := 0; r < 2; r++ {
				for k := range c {
					s := ""
					for i := range c {
						s += strconv.Itoa(c[(k+i)%len(c)]) + "."
					}
					if best == "" || s < best {
						best = s
					}
				}
				for x, y := 0, len(c)-1; x < y; x, y = x+1, y-1 {
					c[x], c[y] = c[y], c[x]
				}
			}
			m[best] = true
		}
	}
	var r []string
	for k := range m {
		r = append(r, strings.TrimSuffix(k, "."))
	}
	sort.Strings(r)
	return r
}
