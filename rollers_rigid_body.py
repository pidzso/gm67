"""Check of the plane rollers J49, J55 and the snub cube that shares no code with the other programs: the solids are built from
coordinates, rolled as rigid bodies (rotation about an edge until the next face is flat), and a roll counts only if the new bottom face
has the same vertex set as the neighbouring tile. BFS in a disc of radius W; reports how many tiles with centre within r of the start tile are reached.
One hand of the snub cube must succeed and the other fail (names of the hands are only labels). Mutation test: the same solids on a tiling where they must fail (4^4 for J49, J55; unit squares)."""
import math, itertools
import numpy as np
Z = [np.array([math.cos(k * math.pi / 6), math.sin(k * math.pi / 6)]) for k in range(12)]
def faces(V):
    V = np.array(V, float); V = V - V.mean(0); F = {}
    for a, b, c in itertools.combinations(range(len(V)), 3):
        n = np.cross(V[b] - V[a], V[c] - V[a]); l = np.linalg.norm(n)
        if l < 1e-9: continue
        n /= l; h = n @ V[a]
        if h < 0: n, h = -n, -h
        s = V @ n
        if s.max() < h + 1e-7: F[frozenset(np.nonzero(s > h - 1e-7)[0])] = n
    out = []
    for f, n in F.items():
        c = V[list(f)].mean(0); u = V[min(f)] - c; w = np.cross(n, u)
        g = sorted(f, key=lambda i: math.atan2((V[i] - c) @ w, (V[i] - c) @ u)); out.append(g)
        for i in range(len(g)): assert abs(np.linalg.norm(V[g[i]] - V[g[i - 1]]) - 1) < 1e-7
    return V, out
def prism(n):
    r = .5 / math.sin(math.pi / n); return [(r * math.cos(2 * math.pi * k / n), r * math.sin(2 * math.pi * k / n), z) for k in range(n) for z in (-.5, .5)]
def aug(n, sides):
    P = prism(n); a = .5 / math.tan(math.pi / n) + math.sqrt(.5); return P + [(a * math.cos(2 * math.pi * (k + .5) / n), a * math.sin(2 * math.pi * (k + .5) / n), 0) for k in sides]
def snub(m):
    t = max(np.roots([1, -1, -1, -1]).real); P = []
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1, -1), repeat=3):
            par = np.linalg.det(np.eye(3)[list(p)]) * s[0] * s[1] * s[2]
            if par * m > 0: q = (1, 1 / t, t); P.append([s[i] * q[p[i]] for i in range(3)])
    P = np.array(P); d = min(np.linalg.norm(P[0] - x) for x in P[1:]); return P / d
def tiling(name):
    w = next(l for l in open('tilings/theorem_A_tilings.txt') if l.startswith(name + ' ')).split()
    return [np.array(list(map(int, w[2:6]))), np.array(list(map(int, w[6:10])))], w[11:]
def place(L, T, W):
    xy = lambda p: sum(p[i] * Z[i] for i in range(4)); a, b = xy(L[0]), xy(L[1]); ed = {}; cen = []
    for t in T:
        n, p, k = t.split(':'); n = int(n); k = int(k); v = xy(list(map(int, p.split(',')))); Q = [v]
        for i in range(n - 1): Q.append(Q[-1] + Z[(k + i * 12 // n) % 12])
        Q = np.array(Q); c = Q.mean(0)
        for i in range(-40, 41):
            for j in range(-40, 41):
                o = i * a + j * b
                if np.linalg.norm(c + o) < W:
                    R = Q + o; ix = len(cen); cen.append((c + o, frozenset(key(x) for x in R), R))
                    for r in range(n): ed[(key(R[r]), key(R[(r + 1) % n]))] = ix
    return ed, cen
key = lambda x: (round(x[0] * 200) , round(x[1] * 200))
def near(K1, R): return len(K1) == len(R)
def run(V, F, ed, cen, r):
    E = {(f[i], f[(i + 1) % len(f)]): q for q, f in enumerate(F) for i in range(len(f))}
    start = min(range(len(cen)), key=lambda i: np.linalg.norm(cen[i][0])); T = cen[start][2]; n = len(T); best = 0; res = None; seen = set()
    for q, f in enumerate(F):
        if len(f) != n: continue
        for al in range(n):
            if (start, q, f[al]) in seen: continue
            # bottom face is clockwise seen from above: solid vertex f[(al-i)%n] sits on tile vertex i
            st = [(start, q, f[al])]; seen.add(st[0]); pos = {}; tiles = {start}
            A = np.array([V[f[(al - i) % n]] for i in range(n)]); B = np.c_[T, np.zeros(n)]
            pos[st[0]] = rigid(A, B)
            while st:
                s = st.pop(); t, g, v0 = s; R, o = pos[s]; X = V @ R.T + o; G = F[g]
                for i in range(len(G)):
                    a, b = G[i], G[(i + 1) % len(G)]; h = E[(b, a)]            # neighbour face over the edge a b
                    t2 = ed.get((key(X[a]), key(X[b])))                        # neighbour tile has the edge in direction a->b
                    if t2 is None or len(F[h]) != len(cen[t2][2]): continue
                    H = F[h]; ax = X[b] - X[a]; m = X[H].mean(0) - X[a]; m = m - (m @ ax) * ax; up = np.array([0, 0, 1.]); side = X[G].mean(0) - X[a]; side = side - (side @ ax) * ax
                    side = -side / np.linalg.norm(side); m /= np.linalg.norm(m); c = m @ side; sn = np.cross(m, side) @ ax
                    K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]]); Q = np.eye(3) + sn * K + (1 - c) * K @ K
                    Y = (X - X[a]) @ Q.T + X[a]; assert Y[:, 2].min() > -1e-6
                    if not match(Y[H], cen[t2][2]): continue
                    j = min(range(len(H)), key=lambda z: np.linalg.norm(Y[H[z]][:2] - cen[t2][2][0])); s2 = (t2, h, H[j])
                    if s2 in seen: continue
                    seen.add(s2); tiles.add(t2); pos[s2] = rigid(np.array([V[H[(j - z) % len(H)]] for z in range(len(H))]), np.c_[cen[t2][2], np.zeros(len(H))]); st.append(s2)
            ins = [i for i, c in enumerate(cen) if np.linalg.norm(c[0]) < r]; got = sum(i in tiles for i in ins)
            if got > best or res is None: best = got; res = (got, len(ins), len(tiles), len(cen))
            if got == len(ins): return res
    return res
def match(P, T): return all(min(np.linalg.norm(p[:2] - t) for t in T) < 1e-5 and abs(p[2]) < 1e-5 for p in P)
def rigid(A, B):
    a, b = A.mean(0), B.mean(0); fr = lambda M, c, s: (lambda u, w: np.c_[u, w, np.cross(u, w)])(*(lambda e, f: (e, (f - (f @ e) * e) / np.linalg.norm(f - (f @ e) * e)))((M[0] - c) / np.linalg.norm(M[0] - c), M[1] - c))
    R = fr(B, b, 1) @ fr(A, a, 1).T; return R, b - R @ a
S = {'J49': aug(3, [0]), 'J55': aug(6, [0, 3]), 'snub': snub(1), 'snub mirror': snub(-1)}; W, r = 12, 5
for nm, fn in (('J49', 'J49'), ('J55', 'J55'), ('snub', 'snub_cube'), ('snub mirror', 'snub_cube')):
    V, F = faces(S[nm]); ed, cen = place(*tiling(fn), W); res = run(V, F, ed, cen, r); print(nm, 'faces', dict((n, sum(len(f) == n for f in F)) for n in (3, 4, 6)), ': met', res[0], 'of', res[1], 'tiles within distance', r, 'of the start; walk kept within distance', W, ':', 'EVERY TILE MET' if res[0] == res[1] else 'tiles missed', flush=True)
sq = ([np.array([1, 0, 0, 0]), np.array([0, 0, 0, 1])], ['4:0,0,0,0:0'])
for nm in ('J49', 'J55'): V, F = faces(S[nm]); res = run(V, F, *place(*sq, W), r); print('control', nm, 'on 4^4 : met', res[0], 'of', res[1], ':', 'EVERY TILE MET' if res[0] == res[1] else 'tiles missed', flush=True)
