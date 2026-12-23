"""All solids of Table 1 of Baes et al. (up to mirror image) and controls, from vertex coordinates.
Coordinates (float) are only a construction aid: every solid is certified by: all edges of the hull equal 1,
face vector equal to the published one (typed below), Euler, every directed edge used once.
Output of build(): dict name -> (sizes, adj); faces are listed ccw seen from outside,
adj[f][i] = (g, j): edge i of f (vertex i -> i+1) is edge j of g.
Run alone: prints the certification table and writes
solids/solid_coordinates.json (vertices and face lists, faces counterclockwise from outside),
solids/solids_first.json (face sizes and neighbours over the edges),
solids/table1_faces.txt (the 87 solids of Table 1, both hands of the six chiral ones, face lists only)."""
import math, itertools, sys, json
import numpy as np
from scipy.spatial import ConvexHull
from collections import Counter

PHI = (1 + 5 ** .5) / 2


def hull(P):
    P = np.array(P, float)
    keep = []
    for p in P:
        if all(np.linalg.norm(p - q) > 1e-6 for q in keep):
            keep.append(p)
    P = np.array(keep)
    h = ConvexHull(P)
    groups = []
    for simp, eq in zip(h.simplices, h.equations):
        for g in groups:
            if np.linalg.norm(g[0] - eq) < 1e-6:
                g[1].update(simp.tolist()); break
        else:
            groups.append((eq, set(simp.tolist())))
    F = []
    for eq, vs in groups:
        n = eq[:3]; vs = list(vs); c = P[vs].mean(0)
        u = P[vs[0]] - c; u /= np.linalg.norm(u); w = np.cross(n, u)
        vs.sort(key=lambda v: math.atan2((P[v] - c) @ w, (P[v] - c) @ u))
        F.append(vs)
    F.sort(key=lambda f: (len(f), sorted(f)))
    E = {}
    for fi, f in enumerate(F):
        for i in range(len(f)):
            e = (f[i], f[(i + 1) % len(f)])
            assert e not in E
            E[e] = (fi, i)
    for a, b in E:
        assert (b, a) in E
        assert abs(np.linalg.norm(P[a] - P[b]) - 1) < 1e-6, ('edge', np.linalg.norm(P[a] - P[b]))
    for f in F:
        r = np.linalg.norm(P[f] - P[f].mean(0), axis=1); assert r.max() - r.min() < 1e-6, 'face not regular'
    used = {a for a, b in E}
    assert len(used) == len(P), 'point not a vertex'
    assert len(P) - len(E) // 2 + len(F) == 2
    return P, F


def ring(n, z, off=0.0):
    r = 0.5 / math.sin(math.pi / n)
    return [(r * math.cos(2 * math.pi * k / n + off), r * math.sin(2 * math.pi * k / n + off), z) for k in range(n)]


def prism(n): return ring(n, 0) + ring(n, 1)


def antiprism(n):
    r = 0.5 / math.sin(math.pi / n)
    h = math.sqrt(1 - (2 * r * math.sin(math.pi / (2 * n))) ** 2)
    return ring(n, 0) + ring(n, h, math.pi / n)


def pyramid(n):
    r = 0.5 / math.sin(math.pi / n)
    return ring(n, 0) + [(0, 0, math.sqrt(1 - r * r))]


def cupola(n):
    a = ring(2 * n, 0, math.pi / (2 * n)); r = 0.5 / math.sin(math.pi / n); R = 0.5 / math.sin(math.pi / (2 * n))
    # top n-gon with edges parallel to alternate base edges
    top0 = ring(n, 0, 0)
    d2 = min((R * math.cos(math.pi / (2 * n)) - r) ** 2 + (R * math.sin(math.pi / (2 * n))) ** 2 for _ in [0])
    h = math.sqrt(1 - d2)
    return a + ring(n, h, 0)


def icosahedron():
    P = []
    for a in (-.5, .5):
        for b in (-PHI / 2, PHI / 2):
            P += [(0, a, b), (a, b, 0), (b, 0, a)]
    return P


def cyc(p): return [p, (p[1], p[2], p[0]), (p[2], p[0], p[1])]


def signs(p): return {tuple(s * x for s, x in zip(sg, p)) for sg in itertools.product((1, -1), repeat=3)}


def from_orbits(reps, scale, perm='all'):
    P = set()
    for p in reps:
        ps = itertools.permutations(p) if perm == 'all' else cyc(p)
        for q in ps:
            P |= {tuple(round(x * scale, 12) + 0.0 for x in s) for s in signs(q)}
    return sorted(P)


def icosidodeca(): return from_orbits([(0, 0, PHI), (.5, PHI / 2, PHI ** 2 / 2)], 1, 'cyc')
def dodeca(): return from_orbits([(1, 1, 1), (0, 1 / PHI, PHI)], PHI / 2, 'cyc')
def rid(): return from_orbits([(1, 1, PHI ** 3), (PHI ** 2, PHI, 2 * PHI), (2 + PHI, 0, PHI ** 2)], .5, 'cyc')
def tdod(): return from_orbits([(0, 1 / PHI, 2 + PHI), (1 / PHI, PHI, 2 * PHI), (PHI, 2, PHI + 1)], PHI / 2, 'cyc')
def tico(): return from_orbits([(0, 1, 3 * PHI), (1, 2 + PHI, 2 * PHI), (PHI, 2, 2 * PHI + 1)], .5, 'cyc')
def tid(): return from_orbits([(1 / PHI, 1 / PHI, 3 + PHI), (2 / PHI, PHI, 1 + 2 * PHI), (1 / PHI, PHI ** 2, -1 + 3 * PHI),
                               (2 * PHI - 1, 2, 2 + PHI), (PHI, 3, 2 * PHI)], PHI / 2, 'cyc')


def rotunda():
    P = np.array(icosidodeca()); P, F = hull(P)
    f = next(f for f in F if len(f) == 5)
    n = P[f].mean(0); n /= np.linalg.norm(n)
    return [p for p in P if p @ n > -1e-9]


def snubcube():
    t = 1.839286755214161
    P = set()
    for perm in itertools.permutations(range(3)):
        ev = perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
        for s in itertools.product((1, -1), repeat=3):
            plus = s.count(1)
            if ev == (plus % 2 == 0):
                b = (1, 1 / t, t); P.add(tuple(s[i] * b[perm[i]] for i in range(3)))
    P = np.array(sorted(P)); d = min(np.linalg.norm(P[0] - q) for q in P[1:])
    return P / d


def snubdodeca():
    # rotation orbit of a point on the sphere, solved so that its nearest three kinds of neighbours are equidistant
    from scipy.optimize import fsolve
    ax5 = np.array([0, 1, PHI]); ax5 = ax5 / np.linalg.norm(ax5)
    ax3 = np.array([1, 1, 1]) / 3 ** .5
    def rot(ax, a):
        K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
        return np.eye(3) + math.sin(a) * K + (1 - math.cos(a)) * K @ K
    # choose adjacent axes of the icosahedral group of icosahedron(): vertex (0,.5,PHI/2), face centre next to it, edge mid
    I = np.array(icosahedron()); v = max(I, key=lambda p: p @ ax5)
    nb = [q for q in I if abs(np.linalg.norm(q - v) - 1) < 1e-9]
    a = nb[0]; b = next(q for q in nb[1:] if abs(np.linalg.norm(q - a) - 1) < 1e-9)
    f3 = v + a + b; f3 /= np.linalg.norm(f3); e2 = v + a; e2 /= np.linalg.norm(e2); v5 = v / np.linalg.norm(v)
    R5, R3, R2 = rot(v5, 2 * math.pi / 5), rot(f3, 2 * math.pi / 3), rot(e2, math.pi)
    G = [np.eye(3)]; i = 0
    while i < len(G):
        for R in (R5, R3, R2):
            M = R @ G[i]
            if all(np.abs(M - N).max() > 1e-6 for N in G): G.append(M)
        i += 1
    assert len(G) == 60
    def fun(x):
        p = x[0] * v5 + x[1] * f3 + x[2] * e2
        return [np.linalg.norm(p - R @ p) - 1 for R in (R5, R3, R2)]
    for start in itertools.product((.3, .7, 1.2), repeat=3):
        for m in (1,):
            x, info, ok, _ = fsolve(fun, start, full_output=True)
            if ok != 1 or min(x) < 0.01: continue
            p = x[0] * v5 + x[1] * f3 + x[2] * e2
            try:
                P = [M @ p for M in G]; hull(P); return P
            except AssertionError:
                pass
    raise RuntimeError('snub dodecahedron')


def attach(A, fa, B, nb, pred, sel=None):
    """glue B by an nb-face onto face fa (vertex list) of hull A; all twists tried, first hull for which pred(P,F) holds"""
    P, F = A; PB, FB = hull(B)
    fbs = [f for f in FB if len(f) == nb]
    fb = fbs[0] if sel is None else sel(PB, fbs)
    va = [P[v] for v in fa]
    ca = np.mean(va, 0); na = np.cross(va[1] - va[0], va[2] - va[1]); na /= np.linalg.norm(na)
    vb = [PB[v] for v in fb][::-1]
    cb = np.mean(vb, 0); nbv = np.cross(vb[1] - vb[0], vb[2] - vb[1]); nbv /= np.linalg.norm(nbv)  # inward of B
    out = []
    for tw in range(nb):
        ua = va[tw] - ca; ua /= np.linalg.norm(ua); ub = vb[0] - cb; ub /= np.linalg.norm(ub)
        Ma = np.array([ua, np.cross(na, ua), na]).T; Mb = np.array([ub, np.cross(nbv, ub), nbv]).T
        R = Ma @ Mb.T
        Q = [R @ (p - cb) + ca for p in PB]
        try:
            H = hull(list(P) + Q)
        except AssertionError:
            continue
        if pred is None or pred(H): return H
        out.append(H)
    raise RuntimeError('attach failed')


def amap(H):
    P, F = H; E = {}
    for fi, f in enumerate(F):
        for i in range(len(f)): E[(f[i], f[(i + 1) % len(f)])] = (fi, i)
    return [len(f) for f in F], [[E[(f[(i + 1) % len(f)], f[i])] for i in range(len(f))] for f in F]


def pairs(H, z=None):
    s, a = amap(H); return Counter(tuple(sorted((s[f], s[g]))) for f in range(len(s)) for g, _ in a[f] if True)


def big(H, n): return next(f for f in H[1] if len(f) == n)


def nauts(m):
    """number of orientation-preserving and -reversing combinatorial automorphisms"""
    s, a = m
    def ext(f0, i0, rev):
        mp = {0: (f0, i0)}; st = [0]
        if s[f0] != s[0]: return False
        while st:
            f = st.pop(); g, o = mp[f]
            for i in range(s[f]):
                h, j = a[f][i]; i2 = (o - i if rev else o + i) % s[g]; h2, j2 = a[g][i2]
                if s[h] != s[h2]: return False
                o2 = (j2 + j if rev else j2 - j) % s[h2]
                if h in mp:
                    if mp[h] != (h2, o2): return False
                else: mp[h] = (h2, o2); st.append(h)
        return True
    return tuple(sum(ext(f, i, r) for f in range(len(s)) for i in range(s[f])) for r in (False, True))


def opposite_top(H, small, large):
    return None


def chain(parts):
    """parts: list of (coords, bottomsize) glued on the n-gon stack; returns list of all distinct hulls (by twists)"""


def glue_all(A, fa, B, nb):
    res = []
    P, F = A; seen = set()
    PB, FB = hull(B)
    def mk(tw_target):
        cnt = [0]
        def pred(H):
            cnt[0] += 1
            return cnt[0] == tw_target + 1
        return pred
    k = 0
    while True:
        try: H = attach(A, fa, B, nb, mk(k))
        except RuntimeError: break
        res.append(H); k += 1
        if k > 2 * nb: break
    return res


def acr(H, a, b):
    """number of edges between an a-gon and a b-gon"""
    s, ad = amap(H)
    return sum(1 for f in range(len(s)) for g, _ in ad[f] if s[f] == a and s[g] == b) // (2 if a == b else 1)


def vec(H): return dict(sorted(Counter(len(f) for f in H[1]).items()))


COORD = {}


def build(which=None):
    S = {}
    def put(name, H, v):
        assert vec(H) == v, (name, vec(H), v); S[name] = amap(H); COORD[name] = H
    c3, c4, c5, ro = cupola(3), cupola(4), cupola(5), rotunda()
    base = lambda H, n: next(f for f in H[1] if len(f) == n)
    # --- Archimedean and prisms
    D = hull(dodeca()); put('dodecahedron', D, {5: 12})
    s = math.sqrt(2)
    tc = hull(from_orbits([(1, 1 + s, 1 + s)], .5)); put('truncated cube', tc, {3: 8, 8: 6})
    put('truncated octahedron', hull(from_orbits([(0, 1, 2)], 1 / s)), {4: 6, 6: 8})
    put('rhombicuboctahedron', hull(from_orbits([(1, 1, 1 + s)], .5)), {3: 8, 4: 18})
    put('truncated cuboctahedron', hull(from_orbits([(1, 1 + s, 1 + 2 * s)], .5)), {4: 12, 6: 8, 8: 6})
    put('snub cube', hull(snubcube()), {3: 32, 4: 6})
    put('icosidodecahedron', hull(icosidodeca()), {3: 20, 5: 12})
    td = hull(tdod()); put('truncated dodecahedron', td, {3: 20, 10: 12})
    put('truncated icosahedron', hull(tico()), {5: 12, 6: 20})
    R = hull(rid()); put('rhombicosidodecahedron', R, {3: 20, 4: 30, 5: 12})
    put('truncated icosidodecahedron', hull(tid()), {4: 30, 6: 20, 10: 12})
    put('snub dodecahedron', hull(snubdodeca()), {3: 80, 5: 12})
    for n, nm in ((3, 'triangular'), (5, 'pentagonal'), (6, 'hexagonal'), (8, 'octagonal'), (10, 'decagonal'), (12, 'dodecagonal')):
        v = {4: n, n: 2}; put(nm + ' prism', hull(prism(n)), dict(sorted(v.items())))
    for n, nm in ((4, 'square'), (5, 'pentagonal'), (6, 'hexagonal'), (8, 'octagonal'), (10, 'decagonal'), (12, 'dodecagonal')):
        put(nm + ' antiprism', hull(antiprism(n)), {3: 2 * n, n: 2})
    # --- controls
    put('tetrahedron', hull(pyramid(3)), {3: 4}); put('cube', hull(prism(4)), {4: 6}); put('octahedron', hull(antiprism(3)), {3: 8})
    put('icosahedron', hull(icosahedron()), {3: 20})
    put('cuboctahedron', hull(from_orbits([(0, 1, 1)], 1 / s)), {3: 8, 4: 6})
    tt = hull([p for p in {q for r in itertools.product((1, -1), repeat=3) for q in itertools.permutations((1 * r[0], 1 * r[1], 3 * r[2]))} if p[0] * p[1] * p[2] > 0] and
              [tuple(x / (2 * s) for x in p) for p in {q for r in itertools.product((1, -1), repeat=3) for q in itertools.permutations((1 * r[0], 1 * r[1], 3 * r[2]))} if p[0] * p[1] * p[2] > 0])
    put('truncated tetrahedron', tt, {3: 4, 6: 4})
    put('j1', hull(pyramid(4)), {3: 4, 4: 1}); put('j2', hull(pyramid(5)), {3: 5, 5: 1})
    put('j3', hull(c3), {3: 4, 4: 3, 6: 1}); put('j4', hull(c4), {3: 4, 4: 5, 8: 1}); put('j5', hull(c5), {3: 5, 4: 5, 5: 1, 10: 1})
    put('j6', hull(ro), {3: 10, 5: 6, 10: 1})
    def P(n): return hull(prism(n))
    def A(n): return hull(antiprism(n))
    def g(H, n, B, pred=None): return attach(H, base(H, n), B, n, pred)
    tri = lambda H: next(f for f in H[1] if len(f) == 3)
    cube = P(4)
    p3 = P(3)
    j7 = attach(p3, tri(p3), pyramid(3), 3, None); put('j7', j7, {3: 4, 4: 3})
    j8 = attach(cube, cube[1][0], pyramid(4), 4, None); put('j8', j8, {3: 4, 4: 5})
    p5 = P(5); j9 = g(p5, 5, pyramid(5)); put('j9', j9, {3: 5, 4: 5, 5: 1})
    a4 = A(4); j10 = g(a4, 4, pyramid(4)); put('j10', j10, {3: 12, 4: 1})
    a5 = A(5); put('j11', g(a5, 5, pyramid(5)), {3: 15, 5: 1})
    # bipyramid-prisms: second cap on the remaining n-gon / opposite triangle
    def opptri(H):  # triangle of J7 not in the pyramid = triangle all of whose neighbours are squares
        s_, a_ = amap(H); return next(H[1][f] for f in range(len(s_)) if s_[f] == 3 and all(s_[x] == 4 for x, _ in a_[f]))
    put('j14', attach(j7, opptri(j7), pyramid(3), 3, None), {3: 6, 4: 3})
    def oppsq(H):
        s_, a_ = amap(H); return next(H[1][f] for f in range(len(s_)) if s_[f] == 4 and all(s_[x] == 4 for x, _ in a_[f]))
    put('j15', attach(j8, oppsq(j8), pyramid(4), 4, None), {3: 8, 4: 4})
    put('j16', g(j9, 5, pyramid(5)), {3: 10, 4: 5})
    j18 = g(P(6), 6, c3); put('j18', j18, {3: 4, 4: 9, 6: 1})
    j19 = g(P(8), 8, c4); put('j19', j19, {3: 4, 4: 13, 8: 1})
    j20 = g(P(10), 10, c5); put('j20', j20, {3: 5, 4: 15, 5: 1, 10: 1})
    j21 = g(P(10), 10, ro); put('j21', j21, {3: 10, 4: 10, 5: 6, 10: 1})
    j22 = g(A(6), 6, c3); put('j22', j22, {3: 16, 4: 3, 6: 1})
    j23 = g(A(8), 8, c4); put('j23', j23, {3: 20, 4: 5, 8: 1})
    j24 = g(A(10), 10, c5); put('j24', j24, {3: 25, 4: 5, 5: 1, 10: 1})
    j25 = g(A(10), 10, ro); put('j25', j25, {3: 30, 5: 6, 10: 1})
    # bicupolas: ortho = mirror image across the glued face (like meets like)
    C3, C4, C5, RO = hull(c3), hull(c4), hull(c5), hull(ro)
    # J26 gyrobifastigium: two triangular prisms on a square, twisted
    def tr(H): return nauts(amap(H))
    put('j26', attach(p3, next(f for f in p3[1] if len(f) == 4), prism(3), 4, lambda H: acr(H, 3, 3) == 0 and vec(H) == {3: 4, 4: 4}), {3: 4, 4: 4})
    put('j27', attach(C3, big(C3, 6), c3, 6, lambda H: acr(H, 3, 3) == 3), {3: 8, 4: 6})
    put('j28', attach(C4, big(C4, 8), c4, 8, lambda H: acr(H, 3, 3) == 4), {3: 8, 4: 10})
    put('j29', attach(C4, big(C4, 8), c4, 8, lambda H: acr(H, 3, 3) == 0), {3: 8, 4: 10})
    put('j30', attach(C5, big(C5, 10), c5, 10, lambda H: acr(H, 3, 3) == 5), {3: 10, 4: 10, 5: 2})
    put('j31', attach(C5, big(C5, 10), c5, 10, lambda H: acr(H, 3, 3) == 0), {3: 10, 4: 10, 5: 2})
    put('j32', attach(C5, big(C5, 10), ro, 10, lambda H: acr(H, 4, 5) == 5), {3: 15, 4: 5, 5: 7})
    put('j33', attach(C5, big(C5, 10), ro, 10, lambda H: acr(H, 4, 5) == 10), {3: 15, 4: 5, 5: 7})
    put('j34', attach(RO, big(RO, 10), ro, 10, lambda H: acr(H, 5, 5) == 5), {3: 20, 5: 12})
    v = {3: 8, 4: 12}
    put('j35', attach(j18, big(j18, 6), c3, 6, lambda H: tr(H) == (6, 6) and acr(H, 3, 4) == 24 and ortho(H, 3)), v)
    put('j36', attach(j18, big(j18, 6), c3, 6, lambda H: not ortho(H, 3)), v)
    put('j37', attach(j19, big(j19, 8), c4, 8, lambda H: tr(H) == (8, 8)), {3: 8, 4: 18})
    v = {3: 10, 4: 20, 5: 2}
    put('j38', attach(j20, big(j20, 10), c5, 10, lambda H: ortho(H, 3)), v)
    put('j39', attach(j20, big(j20, 10), c5, 10, lambda H: not ortho(H, 3)), v)
    # J40/J41: through the prism square, ortho when cupola triangle faces rotunda pentagon (aligned end pentagons)
    v = {3: 15, 4: 15, 5: 7}
    put('j40', attach(j20, big(j20, 10), ro, 10, lambda H: thru(H, 3, 5) == 5), v)
    put('j41', attach(j20, big(j20, 10), ro, 10, lambda H: thru(H, 3, 5) == 0), v)
    v = {3: 20, 4: 10, 5: 12}
    put('j42', attach(j21, big(j21, 10), ro, 10, lambda H: thru(H, 5, 5) == 5), v)
    put('j43', attach(j21, big(j21, 10), ro, 10, lambda H: thru(H, 5, 5) == 0), v)
    put('j44', attach(j22, big(j22, 6), c3, 6, None), {3: 20, 4: 6})
    put('j45', attach(j23, big(j23, 8), c4, 8, None), {3: 24, 4: 10})
    put('j46', attach(j24, big(j24, 10), c5, 10, None), {3: 30, 4: 10, 5: 2})
    put('j47', attach(j24, big(j24, 10), ro, 10, None), {3: 35, 4: 5, 5: 7})
    put('j48', attach(j25, big(j25, 10), ro, 10, None), {3: 40, 5: 12})
    # augmented prisms
    sqs = lambda H: [f for f in H[1] if len(f) == 4]
    def aug(H, fs):  # attach square pyramids on given squares (by vertex coordinates)
        P0 = H[0]; tgt = [np.array([P0[v] for v in f]) for f in fs]
        for t in tgt:
            f = next(f for f in H[1] if len(f) == 4 and np.abs(np.mean(H[0][f], 0) - t.mean(0)).max() < 1e-6)
            H = attach(H, f, pyramid(4), 4, None)
        return H
    def side(H):  # squares of a prism in cyclic order
        c = np.mean(H[0], 0); return sorted(sqs(H), key=lambda f: math.atan2(*(np.mean(H[0][f], 0) - c)[:2]))
    q = side(p3); put('j49', aug(p3, q[:1]), {3: 6, 4: 2}); put('j50', aug(p3, q[:2]), {3: 10, 4: 1}); put('j51', aug(p3, q), {3: 14})
    q = side(p5); put('j52', aug(p5, q[:1]), {3: 4, 4: 4, 5: 2}); put('j53', aug(p5, [q[0], q[2]]), {3: 8, 4: 3, 5: 2})
    p6 = P(6); q = side(p6)
    put('j54', aug(p6, q[:1]), {3: 4, 4: 5, 6: 2}); put('j55', aug(p6, [q[0], q[3]]), {3: 8, 4: 4, 6: 2})
    put('j56', aug(p6, [q[0], q[2]]), {3: 8, 4: 4, 6: 2}); put('j57', aug(p6, [q[0], q[2], q[4]]), {3: 12, 4: 3, 6: 2})
    # augmentations of dodecahedron, truncated cube, truncated dodecahedron (cupola: any twist giving a legal hull; the other
    # twist would give another gluing, the Johnson one is fixed by: square of the cupola next to the triangles)
    def nrm(H, f): return np.mean(H[0][f], 0)
    def faces(H, n): return [f for f in H[1] if len(f) == n]
    def pick(H, n, dots):
        fs = faces(H, n); L = np.linalg.norm(nrm(H, fs[0])); out = []
        cs = [nrm(H, f) / L for f in fs]
        return cs
    def multi(H, n, cs, B, pred):
        for k, c in enumerate(cs):
            f = max(faces(H, n), key=lambda f: nrm(H, f) @ c / np.linalg.norm(nrm(H, f)))
            H = attach(H, f, B, n, pred(k) if pred else None)
        return H
    cs = pick(D, 5, 0); c0 = cs[0]
    par = next(c for c in cs if c @ c0 < -.99); met = [c for c in cs if abs(c @ c0 + 1 / 5 ** .5) < 1e-6]
    m1 = met[0]; m2 = next(c for c in met if abs(c @ m1 + 1 / 5 ** .5) < 1e-6)
    pr = lambda n: pyramid(n)
    put('j58', multi(D, 5, [c0], pr(5), None), {3: 5, 5: 11}); put('j59', multi(D, 5, [c0, par], pr(5), None), {3: 10, 5: 10})
    put('j60', multi(D, 5, [c0, m1], pr(5), None), {3: 10, 5: 10}); put('j61', multi(D, 5, [c0, m1, m2], pr(5), None), {3: 15, 5: 9})
    I = icosahedron(); I0 = [np.array(p) for p in I]
    f0 = I0[0]; n1 = next(q for q in I0 if abs(np.linalg.norm(q - f0) - PHI) < 1e-6)
    n2 = next(q for q in I0 if abs(np.linalg.norm(q - f0) - PHI) < 1e-6 and abs(np.linalg.norm(q - n1) - PHI) < 1e-6)
    rem = [f0, n1, n2]
    J63 = hull([p for p in I0 if all(np.linalg.norm(p - r) > 1e-6 for r in rem)]); put('j63', J63, {3: 5, 5: 3})
    s_, a_ = amap(J63); f = next(J63[1][f] for f in range(len(s_)) if s_[f] == 3 and all(s_[x] == 5 for x, _ in a_[f]) and
                                 all(s_[a_[x][(y + 2) % 5][0]] == 3 for x, y in a_[f]))
    done = False
    for f in [J63[1][f] for f in range(len(s_)) if s_[f] == 3 and all(s_[x] == 5 for x, _ in a_[f])]:
        H = attach(J63, f, pyramid(3), 3, None); put('j64', H, {3: 7, 5: 3}); print('j64 sym', tr(H)) if __name__ == '__main__' else None
        if tr(H) == (3, 3): done = True; break
    assert done
    put('j65', attach(tt, big(tt, 6), c3, 6, lambda H: acr(H, 3, 3) == 0), {3: 8, 4: 3, 6: 3})
    notri = lambda k: (lambda H: acr(H, 3, 3) == 0)
    cs = pick(tc, 8, 0); c0 = cs[0]; op = next(c for c in cs if c @ c0 < -.99)
    put('j66', multi(tc, 8, [c0], c4, notri), {3: 12, 4: 5, 8: 5}); put('j67', multi(tc, 8, [c0, op], c4, notri), {3: 16, 4: 10, 8: 4})
    cs = pick(td, 10, 0); c0 = cs[0]
    par = next(c for c in cs if c @ c0 < -.99); met = [c for c in cs if abs(c @ c0 + 1 / 5 ** .5) < 1e-6]
    m1 = met[0]; m2 = next(c for c in met if abs(c @ m1 + 1 / 5 ** .5) < 1e-6)
    for nm, cc, v in (('j68', [c0], {3: 25, 4: 5, 5: 1, 10: 11}), ('j69', [c0, par], {3: 30, 4: 10, 5: 2, 10: 10}),
                      ('j70', [c0, m1], {3: 30, 4: 10, 5: 2, 10: 10}), ('j71', [c0, m1, m2], {3: 35, 4: 15, 5: 3, 10: 9})):
        put(nm, multi(td, 10, cc, c5, notri), v)
    # gyrations and diminishings of the rhombicosidodecahedron
    cs = pick(R, 5, 0); c0 = cs[0]
    par = next(c for c in cs if c @ c0 < -.99); met = [c for c in cs if abs(c @ c0 + 1 / 5 ** .5) < 1e-6]
    m1 = met[0]; m2 = next(c for c in met if abs(c @ m1 + 1 / 5 ** .5) < 1e-6)
    def cap(c): # vertices of the pentagon at c
        P0, F0 = R; f = max((f for f in F0 if len(f) == 5), key=lambda f: np.mean(P0[f], 0) @ c); return [P0[v] for v in f]
    def rot(ax, a):
        ax = ax / np.linalg.norm(ax); K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
        return np.eye(3) + math.sin(a) * K + (1 - math.cos(a)) * K @ K
    def ridmod(gy, di):
        Pts = [np.array(p) for p in R[0]]
        for c in gy + di:
            cp = cap(c); Pts = [p for p in Pts if all(np.linalg.norm(p - q) > 1e-6 for q in cp)]
            if any(c is x for x in gy): Pts += [rot(c, math.pi / 5) @ q for q in cp]
        return hull(Pts)
    full = {3: 20, 4: 30, 5: 12}
    put('j72', ridmod([c0], []), full); put('j73', ridmod([c0, par], []), full); put('j74', ridmod([c0, m1], []), full)
    put('j75', ridmod([c0, m1, m2], []), full)
    d1 = {3: 15, 4: 25, 5: 11, 10: 1}; d2 = {3: 10, 4: 20, 5: 10, 10: 2}
    put('j76', ridmod([], [c0]), d1); put('j77', ridmod([par], [c0]), d1); put('j78', ridmod([m1], [c0]), d1)
    put('j79', ridmod([m1, m2], [c0]), d1); put('j80', ridmod([], [c0, par]), d2); put('j81', ridmod([], [c0, m1]), d2)
    put('j82', ridmod([m2], [c0, m1]), d2); put('j83', ridmod([], [c0, m1, m2]), {3: 5, 4: 15, 5: 9, 10: 3})
    # J91: D2h, vertices (+-1/2,+-1/2,+-PHI/2), (+-a,0,+-1/2), (0,+-c,0)
    h = PHI / 2; a = .5 + math.sqrt(.75 - (h - .5) ** 2); c = .5 + math.sqrt(.75 - h * h)
    pts = [(x, y, z) for x in (.5, -.5) for y in (.5, -.5) for z in (h, -h)] + [(x, 0, z) for x in (a, -a) for z in (.5, -.5)] + [(0, c, 0), (0, -c, 0)]
    put('j91', hull(pts), {3: 8, 4: 2, 5: 4})
    J92 = j92(); put('j92', J92, {3: 13, 4: 3, 5: 3, 6: 1})
    return S


def j92():
    """C3v: triangle A on top, 6 points B, 3 points C, hexagon D (edge 2, halved at the end); heights solved from unit edges"""
    from scipy.optimize import fsolve
    r3 = 3 ** .5; u = np.array([r3 / 2, .5, 0]); w = np.array([.5, -r3 / 2, 0]); e = np.array([0, 0, 1.0]); m = np.array([r3 / 2, -.5, 0])
    p = (2 * PHI + 1) / r3; zb = 2 * PHI / r3
    B = p * u + w + zb * e; A0 = 2 / r3 * u + (zb + 2 / r3) * e; D0 = np.array([2.0, 0, 0])
    for st in itertools.product((1.5, 2.5, 3.5), (0.5, 1.5, 2)):
        x, _, ok, _ = fsolve(lambda x: [np.linalg.norm(x[0] * m + x[1] * e - B) - 2, np.linalg.norm(x[0] * m + x[1] * e - D0) - 2], st, full_output=True)
        if ok != 1: continue
        pts = []
        for q in (A0, B, B - 2 * w, x[0] * m + x[1] * e, D0, np.array([1, r3, 0])):
            for k in range(3):
                c_, s_ = math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3)
                pts.append(((c_ * q[0] - s_ * q[1]) / 2, (s_ * q[0] + c_ * q[1]) / 2, q[2] / 2))
        try: return hull(pts)
        except AssertionError: pass
    raise RuntimeError('j92')


def thru(H, a, b):
    """count prism squares whose opposite horizontal neighbours are an a-gon and a b-gon; only squares whose two
    other neighbours are squares belong to the prism belt"""
    s, ad = amap(H); n = 0
    for f in range(len(s)):
        if s[f] != 4: continue
        for i in (0, 1):
            if s[ad[f][i + 1][0]] == 4 and s[ad[f][(i + 3) % 4][0]] == 4:
                x, y = s[ad[f][i][0]], s[ad[f][i + 2][0]]
                if (x, y) in ((a, b), (b, a)): n += 1
                break
    return n


def ortho(H, a): return thru(H, a, a) > 0


TABLE1 = ("dodecahedron, truncated cube, truncated octahedron, rhombicuboctahedron, truncated cuboctahedron, snub cube, icosidodecahedron, "
          "truncated dodecahedron, truncated icosahedron, rhombicosidodecahedron, truncated icosidodecahedron, snub dodecahedron, j2, j4, j5, j6, "
          "j7, j9, j18, j19, j20, j21, j23, j24, j25, j32, j33, j34, j35, j36, j38, j39, j40, j41, j42, j43, j45, j46, j47, j48, j49, j52, j53, "
          "j55, j57, j58, j59, j60, j61, j63, j64, j66, j67, j68, j69, j70, j71, j72, j73, j74, j75, j76, j77, j78, j79, j80, j81, j82, j83, "
          "j91, j92, triangular prism, pentagonal prism, hexagonal prism, octagonal prism, decagonal prism, dodecagonal prism, "
          "pentagonal antiprism, octagonal antiprism, decagonal antiprism, dodecagonal antiprism").split(', ')


if __name__ == '__main__':
    S = build(); chiral = []; T = []
    for n, m in S.items():
        a = nauts(m)
        print(f'{n:30s} faces {dict(sorted(Counter(m[0]).items()))} V {2 + sum(m[0]) // 2 - len(m[0])} aut {a}')
        if a[1] == 0: chiral.append(n)
    with open('solids/solids_first.json', 'w', newline='\n') as f:
        json.dump({n: {'size': m[0], 'adj': m[1]} for n, m in S.items()}, f); f.write('\n')
    with open('solids/solid_coordinates.json', 'w', newline='\n') as f:
        L = ['"%s": {"vertices": %s, "faces": %s}' % (n, json.dumps([[round(float(x), 12) + 0.0 for x in p] for p in H[0]]), json.dumps([[int(v) for v in q] for q in H[1]]))
             for n, H in COORD.items()]
        f.write('{\n' + ',\n'.join(L) + '\n}\n')
    for n in TABLE1:
        F = COORD[n][1]; T.append((n, F))
        if n in chiral: T.append((n + ' mirror', [q[::-1] for q in F]))
    with open('solids/table1_faces.txt', 'w', newline='\n') as f:
        for n, F in T: f.write('solid %s %d\n' % (n.replace(' ', '_'), len(F)) + ''.join(' '.join(map(str, q)) + '\n' for q in F))
    print(len(S), 'solids and controls; chiral:', chiral)
    print('Table 1:', len(T), 'solids')
