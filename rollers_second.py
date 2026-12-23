"""rollers_second.py TILING SOLID [break]: second check of a plane roller. Reads the line 'TILING LAT a b c d a b c d TILES n:a,b,c,d:k ...' of
tilings/theorem_A_tilings.txt; TILING_mirror is the mirror image of TILING, SOLID_mirror the mirror image of SOLID.
rollers_second.py all: the eleven plane rollers of Theorem A, one after the other.
(n-gon, first vertex a+bz+cz^2+dz^3 with z = exp(i pi/6), first edge in direction 30k degrees, counterclockwise).
Tiling: exact integers. Solid: built here from coordinates (floats only for convexity and regularity). Rolling: exact, physical orientation.
break = move one tile / drop one tile: must be refused."""
import sys, math, itertools, subprocess
from collections import deque
from fractions import Fraction
Z = [(1, 0, 0, 0)]
for i in range(11): a = Z[-1]; Z.append((-a[3], a[0], a[1] + a[3], a[2]))
add = lambda a, b: tuple(x + y for x, y in zip(a, b)); sub = lambda a, b: tuple(x - y for x, y in zip(a, b)); mul = lambda a, k: tuple(k * x for x in a)
def bad(s): print('REFUSED:', s); sys.exit(1)
if sys.argv[1] == 'all':
    n = 0
    for t, s in (('J45_J46', 'j45'), ('J45_J46', 'j45_mirror'), ('J45_J46', 'j46'), ('J45_J46', 'j46_mirror'), ('snub_cube', 'snub'), ('snub_cube_mirror', 'snub_mirror'),
                 ('J55', 'j55'), ('J49', 'j49'), ('J36', 'j36'), ('J35', 'j35'), ('J18', 'j18')):
        r = subprocess.run([sys.executable, sys.argv[0], t, s], capture_output=True, text=True).stdout; L = r.split('\n'); n += 'PLANE ROLLER' in L
        print(t, s, '|', L[0], '|', next((l for l in L if 'covered ' in l and l.split('covered ')[-1].split(' of ')[0] == l.split(' of ')[-1]), 'none'), '|', L[-2], flush=True)
    print('plane rollers:', n, 'of 11'); sys.exit(0 if n == 11 else 2)
nm = sys.argv[1].replace('_mirror', ''); w = next(l for l in open('tilings/theorem_A_tilings.txt') if l.startswith(nm + ' ')).split()[1:]
A, B = tuple(map(int, w[1:5])), tuple(map(int, w[5:9])); tiles = []
for s in w[10:]:
    n, p, k = s.split(':'); tiles.append((int(n), tuple(map(int, p.split(','))), int(k)))
if sys.argv[1].endswith('_mirror'):  # reflect in the real axis; the edge from the second vertex to the first one becomes edge 0
    cj = lambda p: tuple(sum(p[m] * Z[-m % 12][q] for m in range(4)) for q in range(4))
    A, B = cj(A), cj(B); tiles = [(n, cj(add(p, Z[k])), (6 - k) % 12) for n, p, k in tiles]
if len(sys.argv) > 3:
    if sys.argv[3] == 'move': n, p, k = tiles[5]; tiles[5] = (n, add(p, Z[1]), k)
    if sys.argv[3] == 'drop': tiles.pop()
# lattice coordinates by two pivot columns
i, j = next((i, j) for i in range(4) for j in range(i + 1, 4) if A[i] * B[j] != A[j] * B[i]); D = A[i] * B[j] - A[j] * B[i]
def red(p):
    s = math.floor(Fraction(p[i] * B[j] - p[j] * B[i], D)); t = math.floor(Fraction(A[i] * p[j] - A[j] * p[i], D))
    return sub(p, add(mul(A, s), mul(B, t))), (s, t)
# tiling: every directed edge once, its reverse once
E = {}; ang = {}
for q, (n, p, k) in enumerate(tiles):
    for e in range(n):
        d = (k + e * 12 // n) % 12; r, o = red(p)
        if (r, d) in E: bad('directed edge used twice')
        E[(r, d)] = (q, e, o); ang.setdefault(r, []).extend((d + x) % 12 for x in range(6 - 12 // n)); p = add(p, Z[d])
nb = []
for q, (n, p, k) in enumerate(tiles):
    row = []
    for e in range(n):
        d = (k + e * 12 // n) % 12; p = add(p, Z[d]); r, o = red(p)
        if (r, (d + 6) % 12) not in E: bad('open edge')
        q2, e2, o2 = E[(r, (d + 6) % 12)]; row.append((q2, e2, (o[0] - o2[0], o[1] - o2[1])))
    nb.append(row)
if any(sorted(v) != list(range(12)) for v in ang.values()): bad('sectors at a vertex')
# area: 4*tiles = 4 S + (T + 6 H + 12 dodecagon part) sqrt3 ; cell |A x B| = x/2 + y sqrt3/2
cnt = {n: sum(t[0] == n for t in tiles) for n in (3, 4, 6, 12)}
c = lambda a, b: A[a] * B[b] - A[b] * B[a]; x = c(0, 1) + c(1, 2) + c(2, 3) + 2 * c(0, 3); y = c(0, 2) + c(1, 3)
rat, irr = 4 * cnt[4] + 24 * cnt[12], cnt[3] + 6 * cnt[6] + 12 * cnt[12]
if (rat, irr) not in ((2 * x, 2 * y), (-2 * x, -2 * y)): bad('area')
print('tiling ok:', len(tiles), 'tiles', cnt, 'vertices per cell', len(ang))
# solid
h3 = math.sqrt(3) / 2
def hexa(z, r=0): return [(math.cos(math.pi / 3 * m + r), math.sin(math.pi / 3 * m + r), z) for m in range(6)]
def tri(z, r): return [(math.cos(2 * math.pi / 3 * m + r) / math.sqrt(3), math.sin(2 * math.pi / 3 * m + r) / math.sqrt(3), z) for m in range(3)]
def ring(n, z, r=0): return [(math.cos(2 * math.pi * m / n + r) / (2 * math.sin(math.pi / n)), math.sin(2 * math.pi * m / n + r) / (2 * math.sin(math.pi / n)), z) for m in range(n)]
def gyrobicupola(n):  # 2n-gon rings at heights 0 and h, turned by pi/2n against each other, a cupola on each
    ap = lambda k: 1 / (2 * math.tan(math.pi / k)); h = math.sqrt(1 - 1 / (4 * math.cos(math.pi / (4 * n)) ** 2)); hc = math.sqrt(1 - (ap(2 * n) - ap(n)) ** 2); q = math.pi / (2 * n)
    return ring(2 * n, h, 0) + ring(2 * n, 0, q) + ring(n, h + hc, 3 * q) + ring(n, -hc, 4 * q)
def capprism(n, sides):  # prism with square pyramids on some of its squares
    a = 1 / (2 * math.tan(math.pi / n)) + math.sqrt(.5); return ring(n, 0) + ring(n, 1) + [(a * math.cos(math.pi * (2 * m + 1) / n), a * math.sin(math.pi * (2 * m + 1) / n), .5) for m in sides]
def snub():
    t = 1.8
    for _ in range(99): t = (t * t + t + 1) ** (1 / 3)
    P = []
    for i, p in enumerate(((0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0))):
        for s in itertools.product((1, -1), repeat=3):
            if (s[0] * s[1] * s[2] == 1) == (i < 3): u = (s[0], s[1] / t, s[2] * t); P.append(tuple(u[m] for m in p))
    e = min(math.dist(P[0], x) for x in P[1:]); return [tuple(x / e for x in p) for p in P]
def solid(name):
    if name.endswith('_mirror'): return [(x, y, -z) for x, y, z in solid(name[:-7])]
    if name == 'snub': return snub()
    if name in ('j45', 'j46'): return gyrobicupola(5 if name == 'j46' else 4)
    if name == 'j49': return capprism(3, [0])
    if name == 'j55': return capprism(6, [0, 3])
    hc = math.sqrt(2 / 3)
    if name == 'j18': return hexa(0) + hexa(1) + tri(1 + hc, math.pi / 6)
    if name == 'j35': return tri(-hc, math.pi / 6) + hexa(0) + hexa(1) + tri(1 + hc, math.pi / 6)
    if name == 'j36': return tri(-hc, math.pi / 2) + hexa(0) + hexa(1) + tri(1 + hc, math.pi / 6)
    if name == 'j57': return hexa(0) + hexa(1) + [((h3 + math.sqrt(.5)) * math.cos(math.pi / 6 + 2 * math.pi / 3 * m), (h3 + math.sqrt(.5)) * math.sin(math.pi / 6 + 2 * math.pi / 3 * m), .5) for m in range(3)]
V = solid(sys.argv[2]); N = len(V); F = {}
vs = lambda a, b: tuple(x - y for x, y in zip(a, b)); dot = lambda a, b: sum(x * y for x, y in zip(a, b))
cr = lambda a, b: (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
for a, b, d in itertools.permutations(range(N), 3):
    n = cr(vs(V[b], V[a]), vs(V[d], V[a])); s = [dot(n, vs(v, V[a])) for v in V]
    if dot(n, n) > 1e-9 and max(s) < 1e-9: F.setdefault(tuple(m for m in range(N) if abs(s[m]) < 1e-9), n)
faces = []
for f, n in F.items():
    ce = tuple(sum(V[m][t] for m in f) / len(f) for t in range(3)); u = vs(V[f[0]], ce); v = cr(n, u); L = math.sqrt(dot(n, n))
    o = sorted(f, key=lambda m: math.atan2(dot(vs(V[m], ce), v) / L, dot(vs(V[m], ce), u)))  # counterclockwise from outside
    for m in range(len(o)):
        q = vs(V[o[m]], V[o[m - 1]]); assert abs(dot(q, q) - 1) < 1e-9
        assert abs(dot(vs(V[o[m]], ce), vs(V[o[m]], ce)) - dot(u, u)) < 1e-9
    faces.append(o)
assert N - sum(map(len, faces)) // 2 + len(faces) == 2
print('solid', sys.argv[2], 'faces', sorted(map(len, faces)))
# a face on the floor is seen from inside: reverse the cyclic order, so tile edge e (ccw from above) carries (g[s+e], g[s+e+1]) with g clockwise
G = [f[::-1] for f in faces]; where = {(g[m], g[(m + 1) % len(g)]): (q, m) for q, g in enumerate(G) for m in range(len(g))}
def run(t0, f0, s0):
    pos = {(t0, f0, s0): (0, 0)}; Q = deque(pos); gen = []
    while Q:
        t, f, s = st = Q.popleft(); g = G[f]; n = len(g); ox = pos[st]
        for e in range(n):
            a, b = g[(s + e) % n], g[(s + e + 1) % n]; f2, m2 = where[(b, a)]; t2, e2, o = nb[t][e]
            if len(G[f2]) != tiles[t2][0]: continue
            s2 = (t2, f2, (m2 - e2) % len(G[f2])); p2 = (ox[0] + o[0], ox[1] + o[1])
            if s2 not in pos: pos[s2] = p2; Q.append(s2)
            elif pos[s2] != p2: gen.append((p2[0] - pos[s2][0], p2[1] - pos[s2][1]))
    return pos, gen
def hnf(gen):
    a = b = d = 0
    for x, y in set(gen):
        while x: a, b, x, y = (x, y, a - (a // x) * x, b - (a // x) * y)
        d = math.gcd(d, y)
    if a < 0: a, b = -a, -b
    return a, (b % d if d else b), d
best = 0; done = set()
for f0 in range(len(G)):
    for s0 in range(len(G[f0])):
        t0 = 0
        if len(G[f0]) != tiles[t0][0] or (t0, f0, s0) in done: continue
        pos, gen = run(t0, f0, s0); done |= set(pos); a, b, d = hnf(gen)
        if not a or not d: best = max(best, 0); print('start', f0, s0, 'states', len(pos), 'rank < 2, tiles met', len({t for t, _, _ in pos})); continue
        cov = set()
        for (t, _, _), (x, y) in pos.items():
            q = x // a; x -= q * a; y = (y - q * b) % d; cov.add((t, x, y))
        r = len(cov) / (a * d * len(tiles)); best = max(best, r)
        print('start face', f0, 'edge', s0, ': placements mod period', len(pos), 'translations index', a * d, 'covered', len(cov), 'of', a * d * len(tiles))
print('PLANE ROLLER' if best == 1 else 'not a plane roller from tile 0, best %.4f' % best); sys.exit(0 if best == 1 else 2)
