# Lemma 5.2: no 3^6 vertex in a tiling by triangles and squares on which the rhombicuboctahedron (rco) is a plane roller.
# Exact patch search. Points are integer 4-tuples in Z[z], z = zeta_12, z^4 = z^2 - 1.
# usage: vertex36_first.py <solid> <seed> <maxR2> [maxnodes]     solid: rco | cubo    seed: 333333 | 33434 | 33344
# The patch is grown at the incomplete vertex nearest to the origin, both shapes tried at the first free corner.
# Cuts: two tiles on one 30-degree sector, a gap of 30 degrees at a vertex, and Lemma 4.4:
# a triangle of the patch whose (single) state lies in a component of the rolling graph of the patch that has
# no move out of the patch.
import sys, math
sys.setrecursionlimit(100000)
solid, seed, R2 = sys.argv[1], sys.argv[2], float(sys.argv[3])
MAXN = int(sys.argv[4]) if len(sys.argv) > 4 else 10**7

def mulz(p):  # times z
    a, b, c, d = p
    return (-d, a, b + d, c)
Z = [(1, 0, 0, 0)]
for _ in range(11): Z.append(mulz(Z[-1]))
assert mulz(Z[-1]) == Z[0]
def add(p, q): return (p[0]+q[0], p[1]+q[1], p[2]+q[2], p[3]+q[3])
def xy(p):
    x = y = 0.0
    for k in range(4):
        x += p[k]*math.cos(math.pi*k/6); y += p[k]*math.sin(math.pi*k/6)
    return x, y
def n2(p):
    x, y = xy(p); return round(x*x+y*y, 6), round(math.atan2(y, x), 6)

sect = {}   # vertex -> list of 12 (tile index or None)
tiles = []  # (n, d0, verts, dirs)
def place(v, d, n):
    """tile with corner v whose first edge leaves v in direction d; interior on the left"""
    turn = 12//n; w = (12 - 2*turn)//2   # interior angle in sectors
    vs, ds, p, e = [], [], v, d
    for _ in range(n):
        vs.append(p); ds.append(e); p = add(p, Z[e]); e = (e+turn) % 12
    assert p == v
    for q, e in zip(vs, ds):
        s = sect.get(q)
        if s:
            if any(s[(e+i) % 12] is not None for i in range(w)): return False
    t = len(tiles); tiles.append((n, vs, ds))
    for q, e in zip(vs, ds):
        s = sect.setdefault(q, [None]*12)
        for i in range(w): s[(e+i) % 12] = t
    return True
def unplace():
    n, vs, ds = tiles.pop(); w = 6 - 12//n
    for q, e in zip(vs, ds):
        s = sect[q]
        for i in range(w): s[(e+i) % 12] = None
        if all(x is None for x in s): del sect[q]
def gaps_ok(t):
    for q in tiles[t][1]:
        s = sect[q]
        for i in range(12):
            if s[i] is None and s[i-1] is not None and s[(i+1) % 12] is not None: return False
    return True

def nb(t, i):
    """tile across edge i of tile t, and its edge index; None if not placed"""
    n, vs, ds = tiles[t]
    q = vs[(i+1) % n]; e = (ds[i]+6) % 12
    s = sect[q][e]
    if s is None: return None
    # tile s must have an edge leaving q in direction e
    n2_, v2, d2 = tiles[s]
    for j in range(n2_):
        if v2[j] == q and d2[j] == e: return s, j
    raise ValueError("not edge to edge")
def moves(state):
    """neighbours of a state inside the patch and flag open"""
    t, k = state; n = tiles[t][0]; out = []; op = False
    for i in range(n):
        r = nb(t, i)
        if solid == 'cubo':
            want = 4 if n == 3 else 3
            if r is None: op = True; continue
            if tiles[r[0]][0] == want: out.append((r[0], 0))
        else:
            # rco: triangle state 0; square states 'A', 0, 1 (E, triangles across the edges of parity 0 / 1)
            if n == 3: want = ('E',)
            elif k == 'A': want = ('S',)
            elif i % 2 == k: want = (3,)
            else: want = ('A',)
            if r is None: op = True; continue
            s, j = r; m = tiles[s][0]
            if want[0] == 'E' and m == 4: out.append((s, j % 2))
            elif want[0] == 'S' and m == 4: out.append((s, 1 - j % 2))
            elif want[0] == 3 and m == 3: out.append((s, 0))
            elif want[0] == 'A' and m == 4: out.append((s, 'A'))
    return out, op
def lemma4():
    seen = {}
    for t in range(len(tiles)):
        if tiles[t][0] != 3 or (t, 0) in seen: continue
        st = [(t, 0)]; seen[(t, 0)] = 1; op = False
        while st:
            s = st.pop(); o, f = moves(s); op |= f
            for x in o:
                if x not in seen: seen[x] = 1; st.append(x)
        if not op: return False
    return True

nodes = 0; best = 0.0; biggest = 0
def dfs():
    global nodes, best, biggest
    nodes += 1
    if nodes > MAXN: return 'LIMIT'
    biggest = max(biggest, len(tiles))
    inc = [(n2(v), v) for v, s in sect.items() if None in s]
    (r, _), v = min(inc)
    best = max(best, r)
    if r > R2: return 'SURVIVES'
    s = sect[v]
    d = next(i for i in range(12) if s[i] is None and s[i-1] is not None)
    for n in (3, 4):
        if place(v, d, n):
            if gaps_ok(len(tiles)-1) and lemma4():
                x = dfs()
                if x: return x
            unplace()
    return None
d = 0
O = (0, 0, 0, 0)
for c in seed:
    n = int(c); assert place(O, d, n); d += 6 - 12//n
assert d == 12
print(solid, seed, 'R2', R2, 'seed ok', lemma4())
res = dfs()
print('result', res or 'DIES', 'nodes', nodes, 'largest complete radius^2 reached', best, 'max tiles', biggest)
