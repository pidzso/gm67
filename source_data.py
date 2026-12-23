"""source_data.py RESOURCES DATA: reads the two data files uniform_tiling_supertiles.py and regular_faced_polyhedron_nets.py in the
folder RESOURCES (folder _resources of the repository of Baes et al.) and writes into the folder DATA
source_tilings.json (tilings), source_solids.txt (solids as face lists) and source_second.json (input of catalogue_second).
The files are parsed, not executed: only the literal assigned to a name is evaluated. DATA must not be a folder of this package."""
import ast, json, os, sys

src, out = sys.argv[1], sys.argv[2]


def literal(fn, var=None):
    for n in ast.parse(open(os.path.join(src, fn), encoding='utf8').read()).body:
        if isinstance(n, ast.Assign) and var in (None, n.targets[0].id): return ast.literal_eval(n.value)


def lists(d):
    assert all(sorted(v) == list(range(len(v))) for v in d.values()); return {k: [v[i] for i in range(len(v))] for k, v in d.items()}


til = lists(literal('uniform_tiling_supertiles.py')); nets = lists(literal('regular_faced_polyhedron_nets.py', 'all_nets'))
os.makedirs(out, exist_ok=True)
json.dump(til, open(os.path.join(out, 'source_tilings.json'), 'w'))


def cycles(N):
    """face lists with vertices: the start of edge i of face f is the end of the same edge in the neighbouring face"""
    v = {}; F = []
    for f in range(len(N)):
        for i in range(len(N[f])):
            if (f, i) in v: continue
            k = len(set(v.values())); g, j = f, i
            while (g, j) not in v:
                v[g, j] = k; h = N[g][j]; j = (N[h].index(g) + 1) % len(N[h]); g = h
    return [[v[f, i] for i in range(len(N[f]))] for f in range(len(N))]


with open(os.path.join(out, 'source_solids.txt'), 'w', newline='\n') as fo:
    for k, N in nets.items():
        F = cycles(N); V = 1 + max(max(f) for f in F); E = sum(map(len, F)) // 2; assert V - E + len(F) == 2, k
        fo.write('solid %s %d\n' % (k.replace(' ', '_'), len(F)) + ''.join(' '.join(map(str, f)) + '\n' for f in F))

# names of the solids of solids/solids_combinatorial.json that are isomorphic to a net, with the orientation
S = json.load(open('solids/solids_combinatorial.json'))


def neighbours(F, rev):
    d = {(f[k], f[(k + 1) % len(f)]): i for i, f in enumerate(F) for k in range(len(f))}
    N = [[d[f[(k + 1) % len(f)], f[k]] for k in range(len(f))] for f in F]
    return [l[::-1] for l in N] if rev else N


def code(N, f, k):
    num = {f: 0}; q = [(f, k)]; c = []
    for f, k in q:
        r = []
        for g in N[f][k:] + N[f][:k]:
            if g not in num: num[g] = len(num); q.append((g, N[g].index(f)))
            r.append(num[g])
        c.append(tuple(r))
    return c


def iso(A, B):
    if sorted(map(len, A)) != sorted(map(len, B)): return False
    s = code(A, 0, 0); return any(code(B, g, k) == s for g in range(len(B)) for k in range(len(B[g])))


names = {}
for a, N in nets.items():
    hit = [(b, o) for b, F in S.items() for o in (0, 1) if iso(N, neighbours(F, o))]
    if hit: names[a] = next((b for b, o in hit if o == 0), hit[0][0])
json.dump({'Names': names, 'Nets': {k: [l[::-1] for l in v] for k, v in nets.items()}, 'Tilings': [{'Name': k, 'D': v} for k, v in til.items()]},
          open(os.path.join(out, 'source_second.json'), 'w'))
print('tilings', len(til), '; solids', len(nets), '; isomorphic to a solid of solids_combinatorial.json', len(names))
