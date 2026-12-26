"""model.py: solids from coordinates, tilings from tilings.txt, the rolling graph, certificates. Exact integers for tilings and rolling;
floating point only to find the faces of the convex hulls (the face structure is then checked combinatorially)."""
import math, itertools, os
from fractions import Fraction
from collections import deque
HERE = os.path.dirname(os.path.abspath(__file__))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b)); add = lambda a, b: tuple(x + y for x, y in zip(a, b)); dot = lambda a, b: sum(x * y for x, y in zip(a, b))
cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def ring(n, z, turn=0.0): r = .5 / math.sin(math.pi / n); return [(r*math.cos(turn+2*math.pi*k/n), r*math.sin(turn+2*math.pi*k/n), z) for k in range(n)]
def cap(n, z, turn, up):
    """n-gon of a cupola on the 2n-gon ring(2n, z, turn): its edges are over the edges 0, 2, 4, ... of the 2n-gon."""
    base = ring(2*n, z, turn); t = turn + math.pi/(2*n) - math.pi/n; q = ring(n, 0, t)[0]
    h = math.sqrt(1 - (q[0]-base[0][0])**2 - (q[1]-base[0][1])**2); return ring(n, z + up*h, t)
def apex(sq, c):
    """apex of a square pyramid on the square with vertices sq, on the side away from c."""
    m = tuple(sum(p[i] for p in sq)/4 for i in range(3)); u = cross(sub(sq[1], sq[0]), sub(sq[2], sq[0])); L = math.sqrt(dot(u, u))
    s = math.sqrt(.5) / L * (1 if dot(u, sub(m, c)) > 0 else -1); return tuple(m[i] + s*u[i] for i in range(3))
def points(name):
    if name in ('J18', 'J35', 'J36'):
        P = ring(6, 0) + ring(6, 1) + cap(3, 1, 0, 1)
        if name == 'J35': P += cap(3, 0, 0, -1)
        if name == 'J36': P += cap(3, 0, math.pi/3, -1)
        return P
    if name in ('J45', 'J46'):       # antiprism of 2n-gons, a cupola on each
        n = 4 if name == 'J45' else 5; a = ring(2*n, 0)[0]; b = ring(2*n, 0, math.pi/(2*n))[0]
        h = math.sqrt(1 - (a[0]-b[0])**2 - (a[1]-b[1])**2)
        return ring(2*n, 0) + ring(2*n, h, math.pi/(2*n)) + cap(n, 0, 0, -1) + cap(n, h, math.pi/(2*n), 1)
    if name in ('J49', 'J55'):       # prism with pyramids: one on a triangular prism, two on opposite squares of a hexagonal prism
        n = 3 if name == 'J49' else 6; lo, hi = ring(n, 0), ring(n, 1)
        return lo + hi + [apex([lo[k], lo[(k+1) % n], hi[(k+1) % n], hi[k]], (0, 0, .5)) for k in ([0] if n == 3 else [0, 3])]
    if name == 'snubCube':           # t^3 = t^2 + t + 1; even permutations of (+-1, +-1/t, +-t) with an even number of minus signs, odd ones with an odd number
        t = 1.8
        for _ in range(60): t -= (t**3 - t*t - t - 1) / (3*t*t - 2*t - 1)
        P = []; e = math.sqrt(2 + 4*t - 2*t*t); b = (1, 1/t, t)
        for q in itertools.permutations(range(3)):
            odd = sum(q[i] > q[j] for i in range(3) for j in range(i+1, 3)) % 2
            for s in itertools.product((1, -1), repeat=3):
                if s.count(-1) % 2 == odd: P.append(tuple(s[i]*b[q[i]] for i in range(3)))
        e = min(math.dist(P[0], p) for p in P[1:]); return [tuple(x/e for x in p) for p in P]
def solid(name):
    """adj[f][i] = (g, j): edge i of face f is edge j of face g; edges of a face counterclockwise seen from outside."""
    P = points(name); F = {}
    for a, b, c in itertools.permutations(range(len(P)), 3):
        n = cross(sub(P[b], P[a]), sub(P[c], P[a])); s = [dot(n, sub(p, P[a])) for p in P]
        if dot(n, n) > 1e-9 and max(s) < 1e-9: F.setdefault(tuple(i for i, x in enumerate(s) if x > -1e-9), n)
    faces = []
    for f, n in sorted(F.items(), key=lambda z: (len(z[0]), z[0])):
        c = tuple(sum(P[i][k] for i in f)/len(f) for k in range(3)); u = sub(P[f[0]], c); v = cross(n, u); L = math.sqrt(dot(n, n))
        # angles from f[0] in [0, 2 pi): the small shift keeps f[0] first and puts the vertex opposite to it at pi whatever
        # the sign of its rounding error is, so that the numbering of the edges is the same on every machine
        o = sorted(f, key=lambda i: (math.atan2(dot(sub(P[i], c), v)/L, dot(sub(P[i], c), u)) + 1e-6) % (2*math.pi))
        assert all(abs(math.dist(P[o[i-1]], P[o[i]]) - 1) < 1e-9 and abs(math.dist(P[o[i]], c) - math.sqrt(dot(u, u))) < 1e-9 for i in range(len(o)))
        faces.append(o)
    E = {(f[i], f[(i+1) % len(f)]): (k, i) for k, f in enumerate(faces) for i in range(len(f))}
    assert len(E) == sum(map(len, faces)) and len(P) - len(E)//2 + len(faces) == 2
    return [[E[(f[(i+1) % len(f)], f[i])] for i in range(len(f))] for f in faces]
def mirror(adj): return [[(g, len(adj[g])-1-j) for g, j in reversed(a)] for a in adj]
Z = [(1, 0, 0, 0)]
for _ in range(11): a = Z[-1]; Z.append((-a[3], a[0], a[1]+a[3], a[2]))
def load():
    R = {}
    for l in open(os.path.join(HERE, 'tilings.txt')):
        n, A, B, T = l.split('|'); R[n.strip()] = (tuple(map(int, A.split())), tuple(map(int, B.split())), [(int(a), tuple(map(int, b.split(','))), int(c)) for a, b, c in (x.split(':') for x in T.split())])
    return R
def tiling(A, B, T):
    """adj[t][e] = (t2, e2, x, y): beyond edge e of tile t lies the translate of t2 by xA+yB, with its edge e2. Refuses what is no tiling."""
    i, j = next((i, j) for i in range(4) for j in range(i+1, 4) if A[i]*B[j] != A[j]*B[i]); D = A[i]*B[j]-A[j]*B[i]
    def red(p):
        s = math.floor(Fraction(p[i]*B[j]-p[j]*B[i], D)); t = math.floor(Fraction(A[i]*p[j]-A[j]*p[i], D))
        return tuple(p[k]-s*A[k]-t*B[k] for k in range(4)), (s, t)
    E = {}; sec = set()
    for q, (n, p, k) in enumerate(T):
        for e in range(n):
            d = (k + e*12//n) % 12; r, o = red(p); assert (r, d) not in E, 'edge twice'; E[r, d] = (q, e, o)
            for x in range(6-12//n): assert (r, (d+x) % 12) not in sec, 'overlap'; sec.add((r, (d+x) % 12))
            p = add(p, Z[d])
    V = {r for r, _ in sec}; assert len(sec) == 12*len(V), 'gap'
    c = lambda a, b: A[a]*B[b]-A[b]*B[a]; x = c(0, 1)+c(1, 2)+c(2, 3)+2*c(0, 3); y = c(0, 2)+c(1, 3); N = lambda n: sum(t[0] == n for t in T)
    assert (4*N(4), N(3)+6*N(6)) in ((2*x, 2*y), (-2*x, -2*y)), 'area'
    adj = []
    for q, (n, p, k) in enumerate(T):
        row = []
        for e in range(n):
            d = (k + e*12//n) % 12; p = add(p, Z[d]); r, o = red(p); t, f, o2 = E[r, (d+6) % 12]; row.append((t, f, o[0]-o2[0], o[1]-o2[1]))
        adj.append(row)
    return adj
def moves(S, T, s):
    """tile edge i carries face edge r-i (the face on the floor is seen from inside)."""
    t, f, r = s; n = len(T[t])
    for i in range(n):
        g, j = S[f][(r-i) % n]; u, e, x, y = T[t][i]
        if len(S[g]) == len(T[u]): yield i, (u, g, (j+e) % len(S[g])), (x, y)
def hnf(gen):
    a = b = d = 0
    for x, y in gen:
        while x: q = a // x; a, b, x, y = x, y, a-q*x, b-q*y
        d = math.gcd(d, y)
    if a < 0: a, b = -a, -b
    return a, (b % d if d else b), d
def component(S, T, s):
    pos = {s: (0, 0)}; Q = deque([s]); G = set()
    while Q:
        u = Q.popleft()
        for i, v, o in moves(S, T, u):
            p = add(pos[u], o)
            if v not in pos: pos[v] = p; Q.append(v)
            elif pos[v] != p: G.add(sub(p, pos[v]))
    return pos, hnf(G)
def key(H, p): a, b, d = H; k = p[0]//a; return p[0]-k*a, (p[1]-k*b) % d
def states(S, T): return [(t, f, r) for t in range(len(T)) for f in range(len(S)) if len(S[f]) == len(T[t]) for r in range(len(S[f]))]
def components(S, T):
    done = set(); R = []
    for s in states(S, T):
        if s in done: continue
        pos, H = component(S, T, s); done |= set(pos)
        if H[0] and H[2]: cov = len({(k[0],)+key(H, p) for k, p in pos.items()}) / (len(T)*H[0]*H[2])
        else: cov = 0
        R.append((s, pos, H, cov))
    return R
