"""solids_compare.py: the solids of Table 1 of Baes et al. in the four files written by solids_coordinates.py (solids_first.json, table1_faces.txt),
solids_second.py, solids_paths.py and solids_combinatorial.py are the same up to isomorphism of the face structure (mirror images allowed).
Control: the elongated orthocupolarotunda J40 and its gyro form J41 have the same numbers of faces and must be reported as different."""
import json

A = {k: v['adj'] for k, v in json.load(open('solids/solids_first.json')).items()}
B = json.load(open('solids/solids_second.json')); D = json.load(open('solids/solids_paths.json')); E = {}


def adj(F):
    d = {(f[k], f[(k + 1) % len(f)]): [i, k] for i, f in enumerate(F) for k in range(len(f))}
    return [[d[f[(k + 1) % len(f)], f[k]] for k in range(len(f))] for f in F]


for k, F in json.load(open('solids/solids_combinatorial.json')).items(): E[k] = adj(F)
T = {}; L = open('solids/table1_faces.txt').read().split('\n'); i = 0
while L[i]:
    _, n, m = L[i].split(); T[n] = adj([list(map(int, x.split())) for x in L[i + 1:i + 1 + int(m)]]); i += int(m) + 1


def code(N, f, k, s):
    num = {f: 0}; q = [(f, k)]; c = []
    for f, k in q:
        r = []; n = len(N[f])
        for t in range(n):
            g, j = N[f][(k + s * t) % n]
            if g not in num: num[g] = len(num); q.append((g, j))
            r.append(num[g])
        c.append(tuple(r))
    return c


def iso(X, Y):
    if sorted(map(len, X)) != sorted(map(len, Y)): return False
    a = code(X, 0, 0, 1); return any(code(Y, g, k, s) == a for g in range(len(Y)) for k in range(len(Y[g])) for s in (1, -1))


bad = 0; n = 0; m = 0
for name, X in T.items():
    b = name.replace('_mirror', ''); w = b.replace('_', ' '); s = w[0].upper() + w[1:] if w[0] == 'j' and w[1:].isdigit() else w
    e = E.get(b) or E.get(b + '_L')
    c = [A[w], B[s], e] + ([D[w]] if w in D else []); n += len(c)
    for k, Y in enumerate(c):
        if not iso(X, Y): bad += 1; print('DIFF', name, k)
    m += w in D
print('solids of Table 1:', len(T), '; comparisons:', n, '; of these with solids_paths.json:', m, '; differences:', bad)
print('control: J40 and J41 isomorphic:', iso(T['j40'], T['j41']))
