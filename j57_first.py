# Section 9.1, first program: J57 from coordinates in Q(sqrt2, sqrt3). Checks the colours, the states and the rules (R1), (R2),
# Lemma 9.1 for all choices of states at the ten types of vertices, the corners in Proposition 9.4, and Lemma 9.3 for all rolls over an edge.
# Colours: A black, B white, C grey. Controls: the rule on shapes dropped; the kinds of the triangles exchanged in the label.
import itertools, json
from fractions import Fraction as Q
from collections import Counter, defaultdict

# ---------- 1. the solid, coordinates in Q(sqrt2, sqrt3): (a,b,c,d) = a + b r2 + c r3 + d r6
def ad(x, y): return tuple(p + q for p, q in zip(x, y))
def ng(x): return tuple(-p for p in x)
def mu(x, y):
    a, b, c, d = x; e, f, g, h = y
    return (a*e + 2*b*f + 3*c*g + 6*d*h, a*f + b*e + 3*c*h + 3*d*g, a*g + c*e + 2*b*h + 2*d*f, a*h + d*e + b*g + c*f)
def sg2(p, q, n):  # sign of p + q sqrt n
    if p >= 0 and q >= 0: return int(p > 0 or q > 0)
    if p <= 0 and q <= 0: return -1
    s = p*p - n*q*q
    return (1 if s > 0 else -1 if s < 0 else 0) * (1 if p > 0 else -1)
def sgn(x):  # sign of (a + b r2) + r3 (c + d r2)
    a, b, c, d = x
    s, t = sg2(a, b, 2), sg2(c, d, 2)
    if s == 0: return t
    if t == 0 or s == t: return s
    # u^2 - 3 w^2
    u = (a*a + 2*b*b - 3*(c*c + 2*d*d), 2*a*b - 6*c*d)
    return s * sg2(u[0], u[1], 2)
R = lambda a, b=0, c=0, d=0: (Q(a), Q(b), Q(c), Q(d))
h = Q(1, 2)
hexv = [(R(1), R(0)), (R(h), R(0, 0, h)), (R(-h), R(0, 0, h)), (R(-1), R(0)), (R(-h), R(0, 0, -h)), (R(h), R(0, 0, -h))]
P = [(x, y, R(0)) for x, y in hexv] + [(x, y, R(1)) for x, y in hexv]
# apex over lateral square i,i+1 (i = 0,2,4): midpoint times (1 + sqrt2/2 / (sqrt3/2)) = 1 + sqrt6/3 ; height 1/2
for i in (0, 2, 4):
    f = R(1, 0, 0, Q(1, 3))
    P.append(tuple(mu(f, mu(R(h), ad(P[i][k], P[(i+1) % 6][k]))) for k in (0, 1)) + (R(h),))
sub = lambda p, q: tuple(ad(a, ng(b)) for a, b in zip(p, q))
def dot(p, q):
    s = R(0)
    for a, b in zip(p, q): s = ad(s, mu(a, b))
    return s
def cr(p, q): return tuple(ad(mu(p[(i+1) % 3], q[(i+2) % 3]), ng(mu(p[(i+2) % 3], q[(i+1) % 3]))) for i in range(3))
N = len(P)
D = [[dot(sub(p, q), sub(p, q)) for q in P] for p in P]
planes = {}
for a, b, c in itertools.combinations(range(N), 3):
    n = cr(sub(P[b], P[a]), sub(P[c], P[a]))
    s = [sgn(dot(n, sub(p, P[a]))) for p in P]
    if min(s) >= 0 or max(s) <= 0:
        on = frozenset(i for i in range(N) if s[i] == 0)
        if on not in planes: planes[on] = tuple(ng(x) for x in n) if max(s) > 0 else n   # outward
faces = []
for on, n in planes.items():
    nxt = {}
    for u in on:
        for v in on:
            if u != v and all(sgn(dot(n, cr(sub(P[v], P[u]), sub(P[w], P[u])))) > 0 for w in on if w not in (u, v)): nxt[u] = v
    cyc = [min(on)]
    while nxt[cyc[-1]] != cyc[0]: cyc.append(nxt[cyc[-1]])
    assert len(cyc) == len(on) and all(D[cyc[i]][cyc[i-1]] == R(1) for i in range(len(cyc)))
    faces.append(tuple(cyc))      # ccw from outside
print('faces', sorted(Counter(map(len, faces)).items()), 'all edges 1: True')
dire = {}
for i, f in enumerate(faces):
    for a, b in zip(f, f[1:] + f[:1]): dire[a, b] = i
assert len(dire) == 2 * 30 and all((b, a) in dire for a, b in dire)
# compare with the solid of solids_coordinates.py: isomorphism of the oriented face graph
net = [[g for g, _ in l] for l in json.load(open('solids/solids_first.json'))['j57']['adj']]
mine = [[dire[b, a] for a, b in zip(f, f[1:] + f[:1])] for f in faces]
def iso(A, B):
    k = 0
    for f0 in range(len(B)):
        for s0 in range(len(B[f0])):
            if len(B[f0]) != len(A[0]): continue
            m = {0: (f0, s0)}; st = [0]; ok = True
            while st and ok:
                x = st.pop(); y, s = m[x]; n = len(A[x])
                if len(B[y]) != n: ok = False; break
                for j in range(n):
                    u, w = A[x][j], B[y][(s + j) % n]
                    if len(A[u]) != len(B[w]): ok = False; break
                    # edge back
                    t = (B[w].index(y) - A[u].index(x)) % len(B[w])
                    if u in m:
                        if m[u] != (w, t): ok = False; break
                    else: m[u] = (w, t); st.append(u)
            k += ok and len(m) == len(A) == len(B)
    return k
print('isomorphisms to J57 of solids_first.json and to its mirror image:', iso(net, mine), iso(net, [r[::-1] for r in mine]))
# rotations
rot = []
nb = [[j for j in range(N) if D[i][j] == R(1)] for i in range(N)]
f0 = max(faces, key=len)
for g in faces:
    if len(g) != 6: continue
    for s in range(6):
        im = dict(zip(f0, g[s:] + g[:s]))
        for v in range(N):
            if v in im: continue
            c = [w for w in range(N) if all(D[w][im[u]] == D[v][u] for u in f0)]
            if len(c) != 1: break
            im[v] = c[0]
        else:
            if all(D[im[a]][im[b]] == D[a][b] for a in range(N) for b in range(N)) and all((im[a], im[b]) in dire for a, b in dire):
                if all(len(faces[dire[im[a], im[b]]]) == len(faces[dire[a, b]]) for a, b in dire): rot.append(im)
print('rotations', len(rot))
# colours: C = in four triangles only; others 2-coloured along edges not at an apex
col = {v: 'C' for v in range(N) if all(len(f) == 3 for f in faces if v in f)}
st = [min(v for v in range(N) if v not in col)]; col[st[0]] = 'A'
while st:
    v = st.pop()
    for w in nb[v]:
        if col.get(w) == 'C': continue
        if (v, w) not in dire: continue
        o = 'B' if col[v] == 'A' else 'A'
        if w in col: assert col[w] == o
        else: col[w] = o; st.append(w)
# seen from above a face on the ground is run backwards; choose names A,B so that A->B, left triangle has right hexagon
floor = [f[::-1] for f in faces]
left = {}
for i, f in enumerate(floor):
    for a, b in zip(f, f[1:] + f[:1]): left[a, b] = i
def rule():
    r = defaultdict(set)
    for a, b in left: r[col[a] + col[b]].add((len(floor[left[a, b]]), len(floor[left[b, a]])))
    return r
if (3, 6) not in rule()['AB']: col = {v: {'A': 'B', 'B': 'A', 'C': 'C'}[c] for v, c in col.items()}
print('colour classes', Counter(col.values()), 'kept by all rotations', all(col[m[v]] == col[v] for m in rot for v in range(N)))
for k, v in sorted(rule().items()): print('  edge', k, '(left,right) sizes', sorted(v))
# states = flags modulo rotations; state is determined by colours
states = {3: [], 4: [], 6: []}; seen = set(); cols = defaultdict(set)
for f in floor:
    for s in range(len(f)):
        g = f[s:] + f[:s]
        key = min(tuple(m[v] for v in g) for m in rot)
        if key not in seen: seen.add(key); states[len(f)].append(key)
        cols[key].add(tuple(col[v] for v in g))
print('states', {n: [''.join(next(iter(cols[k]))) for k in v] for n, v in states.items()}, 'colouring determines state', len({next(iter(c)) for c in cols.values()}) == len(cols) and all(len(c) == 1 for c in cols.values()))
canon = lambda g: min(tuple(m[v] for v in g) for m in rot)
def roll(g, j, size, j2):
    """solid on tile with floor vertices g (ccw from above), over side j (g[j],g[j+1]) onto a tile of given size whose side j2 is that edge"""
    a, b = g[j], g[(j+1) % len(g)]
    f = floor[left[b, a]]
    if len(f) != size: return None
    k = f.index(b); return canon(tuple(f[(k - j2 + t) % size] for t in range(size)))
# every roll is reversible, and valid iff the colour rule says so
bad = cnt = 0
AB = {(3, 6), (6, 4), (4, 3)}
for n in states:
    for g in states[n]:
        for j in range(n):
            for m in states:
                for j2 in range(m):
                    cnt += 1; r = roll(g, j, m, j2); a, b = col[g[j]], col[g[(j+1) % n]]
                    want = (n == m == 3) if 'C' in a + b else ((n, m) in AB if a == 'A' else (m, n) in AB)
                    bad += (r is not None) != want
                    if r: bad += roll(r, j2, n, j) != g or col[r[j2]] != b or col[r[(j2+1) % m]] != a
print('(R1) and (R2) compared with the solid on', cnt, 'cases (state, side, shape beyond it, side of that): mismatches', bad)

# ---------- 2. Lemma 9.1 at every vertex type, all states of the real solid
ANG = {3: 2, 4: 3, 6: 4}
def types():
    out = set()
    for n in range(3, 7):
        for t in itertools.product((3, 4, 6), repeat=n):
            if sum(ANG[x] for x in t) == 12: out.add(min(min(u[i:] + u[:i] for i in range(n)) for u in (t, t[::-1])))
    return sorted(out)
print('vertex types', types())
def lemma1(cross):
    res = {}
    for t in types():
        n = len(t); c = Counter(); exc = 0
        # vertex at corner 0 of each tile; tile i has side 0 = edge i (leaving v), side size-1 = edge i+1 (coming in)
        M = [[[cross(g, m - 1, m2, 0) == g2 for g2 in states[m2]] for g in states[m]] for m, m2 in zip(t, t[1:] + t[:1])]
        for ch in itertools.product(*[range(len(states[m])) for m in t]):
            u = n - sum(M[i][ch[i]][ch[(i+1) % n]] for i in range(n)); c[u] += 1
            if u < 2: exc += not (u == 0 and t == (3,)*6 and all(col[states[3][x][0]] == 'C' for x in ch))
        res[t] = (dict(sorted(c.items())), exc)
    return res
res = lemma1(roll)
for t, (c, e) in res.items(): print('  uncrossed edges at', t, c, 'exceptions to Lemma 9.1:', e)
def bogus(g, j, size, j2):   # control: colour match alone, shapes ignored
    for r in states[size]:
        if col[r[j2]] == col[g[(j+1) % len(g)]] and col[r[(j2+1) % size]] == col[g[j]]: return r
print('Lemma 9.1: types', len(res), 'exceptions', sum(e for _, e in res.values()))
print('control (rule on shapes dropped): exceptions to Lemma 9.1', sum(e for _, e in lemma1(bogus).values()))
for t in types():
    n = len(t)
    for u in ((t, t[::-1])):
        for i in range(n):
            a, b, c = u[i-1], u[i], u[(i+1) % n]
            if b == 6 and a == 4 and c != 4: print('  hexagon with one square and one other neighbour at a corner:', t)
            if (a, b, c) == (6, 3, 3): print('  hexagon,triangle,triangle in turn:', t)

# ---------- 3. Labels. Z[z] as 4-tuples, z^4 = z^2 - 1. F: z^2 -> -1, z^3 -> i, z -> -i
Z = [(1, 0, 0, 0)]
for _ in range(11):
    a, b, c, d = Z[-1]; Z.append((-d, a, b + d, c))
add = lambda p, q: tuple(x + y for x, y in zip(p, q)); mi = lambda p, q: tuple(x - y for x, y in zip(p, q))
def zm(p, q):
    r = (0,)*4
    for k, x in enumerate(p):
        for l, y in enumerate(q):
            if x*y: r = add(r, tuple(x*y*w for w in Z[k+l]))
    return r
F = lambda p: ((p[0] - p[2]) % 3, (p[3] - p[1]) % 3)
f_add = lambda a, b, s=1: ((a[0] + s*b[0]) % 3, (a[1] + s*b[1]) % 3)
sq3 = mi(add(Z[1], Z[1]), Z[3])
assert F(sq3) == (0, 0) and zm(sq3, sq3) == (3, 0, 0, 0)
for k in range(12):
    for l in range(12):
        a, b = F(Z[k]), F(Z[l]); assert F(zm(Z[k], Z[l])) == ((a[0]*b[0] - a[1]*b[1]) % 3, (a[0]*b[1] + a[1]*b[0]) % 3)
def label(poly, g, flip=False):
    """poly: corners ccw in Z[z]; g: solid vertices on them. Doors are read off the solid."""
    n = len(g); dr = [Z.index(mi(poly[(j+1) % n], poly[j])) for j in range(n)]
    nxt = [len(floor[left[g[(j+1) % n], g[j]]]) for j in range(n)]     # face behind side j
    if n == 4:
        s1 = f_add((0, 0), f_add(F(poly[0]), F(poly[2])), -1); s2 = f_add((0, 0), f_add(F(poly[1]), F(poly[3])), -1); assert s1 == s2
        par = {dr[j] % 2 for j in range(4) if nxt[j] == 6}; assert len(par) == 1
        return s1, 1 if par == {0} else -1
    even = {x % 2 for x in dr}; assert len(even) == 1; even = even == {0}
    if n == 6:
        e = {F(Z[(dr[j] - 3) % 12]) for j in range(6) if nxt[j] == 4}; assert len(e) == 1
        e2 = {F(Z[(dr[j] - 3) % 12]) for j in range(6) if nxt[j] == 3}; assert e2 == {f_add((0, 0), next(iter(e)), -1)}
        hh = add(poly[0], Z[(dr[0] + 2) % 12])
        return f_add(F(hh), next(iter(e)), -1), 1 if even else -1
    c = [col[v] for v in g].index('C'); base = (c + 1) % 3; assert nxt[base] in (4, 6)
    b = F(Z[(dr[base] - 3) % 12]); d = b if (nxt[base] == 4) != flip else f_add((0, 0), b, -1)
    return f_add(F(poly[c]), d, -1), -1 if even else 1
def polygon(p, k, n):   # first side p -> p + z^k, ccw
    out = [p]
    for j in range(n - 1): out.append(add(out[-1], Z[(k + j * 12 // n) % 12]))
    return out
def compare(poly, g, poly2, r, flip=False):
    (J, s), (J2, s2) = label(poly, g, flip), label(poly2, r, flip)
    if {len(g), len(r)} == {3, 6}:
        hx, pg = (g, poly) if len(g) == 6 else (r, poly2); jh, jt = (J, J2) if len(g) == 6 else (J2, J)
        hh = F(add(pg[0], Z[(Z.index(mi(pg[1], pg[0])) + 2) % 12])); e = f_add(hh, jh, -1)
        return s2 == -s and jt == f_add(hh, e) and J != J2
    return (J, s) == (J2, s2)
def universal(flip=False):
    n = bad = 0; hit = Counter(); lab = set()
    for p in itertools.product(range(3), range(3)):
        q = (p[0], p[1], 0, 0)     # F takes all 9 values
        for k in range(12):
            for a in (3, 4, 6):
                for b in (3, 4, 6):
                    p1, p2 = polygon(q, k, a), polygon(add(q, Z[k]), (k + 6) % 12, b)
                    for g in states[a]:
                        lab.add((a, label(p1, g)))
                        r = roll(g, 0, b, 0)
                        if r: n += 1; hit[a, b] += 1; bad += not compare(p1, g, p2, r, flip)
    return n, bad, dict(hit), Counter(a for a, _ in lab)
n, bad, hit, lab = universal()
print('Lemma 9.3, all rolls over an edge in 12 directions and 9 classes of positions: rolls', n, 'violations', bad, 'labels per shape', dict(sorted(lab.items())))
print('  rolls by shapes', hit)
n, bad = universal(True)[:2]
print('control (kinds of the triangles exchanged in the label): rolls', n, 'violations', bad)
