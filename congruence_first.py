"""congruence_first.py SOLID SHAPES M: orbits of placements (first vertex mod M, direction, dart class) under all rolls onto faces of the given sizes,
in ANY tiling. An orbit that does not contain every tile position (n, first vertex mod M, direction) is an invariant.
The floor face is not reversed, so this is the mirror image of the solid; J57 is equal to its mirror image."""
import sys, itertools
from collections import deque, Counter
name, shapes, M = sys.argv[1], set(map(int, sys.argv[2])), int(sys.argv[3])
L = open('solids/table1_faces.txt').read().split('\n'); faces = []
for q, l in enumerate(L):
    if l.startswith('solid ' + name + ' '):
        faces = [list(map(int, x.split())) for x in L[q + 1:q + 1 + int(l.split()[2])]]
D = {}; 
for f, F in enumerate(faces):
    for e in range(len(F)): D[(F[e], F[(e + 1) % len(F)])] = (f, e)
darts = [(f, e) for f in range(len(faces)) for e in range(len(faces[f])) if len(faces[f]) in shapes]
nx = lambda d, k: (d[0], (d[1] + k) % len(faces[d[0]]))
def tw(d): F = faces[d[0]]; return D[(F[(d[1] + 1) % len(F)], F[d[1]])]
cl = {d: len(faces[d[0]]) for d in darts}
while True: # coarsest classes
    sig = {d: (cl[d], cl[nx(d, 1)], cl.get(tw(d), -1)) for d in darts}; ids = {s: i for i, s in enumerate(sorted(set(sig.values())))}
    new = {d: ids[sig[d]] for d in darts}
    if len(ids) == len(set(cl.values())): cl = new; break
    cl = new
rep = {cl[d]: d for d in darts}; K = len(rep)
Z = [(1, 0, 0, 0)]
for i in range(11): a = Z[-1]; Z.append((-a[3], a[0], a[1] + a[3], a[2]))
n_of = {c: len(faces[rep[c][0]]) for c in rep}; C = lambda p: tuple(x % M for x in p); ad = lambda a, b: C(tuple(x + y for x, y in zip(a, b)))
# moves: tile n, first vertex p, direction k of edge 0, dart class c on edge 0
mv = {}
for c in rep:
    n = n_of[c]; out = []
    for e in range(n):
        t = tw(nx(rep[c], e))
        if t in cl: out.append((e, cl[t]))
    mv[c] = out
canon = {} # rotate so that direction is < 12/n
def norm(p, k, c):
    n = n_of[c]; s = 12 // n
    while k >= s: p = ad(p, Z[k]); k = (k + s) % 12; c = cl[nx(rep[c], 1)]
    return p, k, c
seen = {}; orb = 0; res = []
tot = Counter()
for n in shapes: tot[n] = M ** 4 * (12 // n)
for c0 in rep:
    for k0 in range(12 // n_of[c0]):
        for p0 in itertools.product(range(M), repeat=4):
            s = (p0, k0, c0)
            if s in seen: continue
            seen[s] = orb; Q = deque([s]); pos = set(); size = 0
            while Q:
                p, k, c = Q.popleft(); size += 1; n = n_of[c]; pos.add((n, p, k)); s_ = 12 // n; q, d = p, k; j = 0
                for e in range(n):
                    if j < len(mv[c]) and mv[c][j][0] == e:
                        t = norm(ad(q, Z[d]), (d + 6) % 12, mv[c][j][1]); j += 1
                        if t not in seen: seen[t] = orb; Q.append(t)
                    q = ad(q, Z[d]); d = (d + s_) % 12
            orb += 1; cov = Counter(x[0] for x in pos); res.append((size, tuple(sorted((n, cov[n], tot[n]) for n in shapes))))
print(name, sorted(shapes), 'mod', M, 'classes', K, 'orbits', orb)
for r, m in sorted(Counter(res).items(), reverse=True)[:6]: print('  x%d: size %d, tile positions covered (n, got, all): %s' % (m, r[0], r[1]))
