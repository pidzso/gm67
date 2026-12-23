"""Exact verdict of every solid of Table 1 of Baes et al. (and controls) on the 1-uniform tilings 3^6, 4^4, 6^3, 4.8.8, 3.12.12, 4.6.12.
Tilings as gluings on a torus (typed by hand), checked: every edge glued once, angle sum 360 at every vertex, Euler characteristic 0,
connected; so the universal cover is the tiling with that vertex type. Rolling with voltages in Z^2."""
import json
from math import gcd
from fractions import Fraction as F
S = json.load(open('solids/solids_first.json')); T1 = {l.split()[1].replace('_', ' ') for l in open('solids/table1_faces.txt') if l.startswith('solid')}; YES = []
def hnf(gens):
    """lattice in Z^2: returns (a,b,c): basis (a,b),(0,c) with a,c>=0"""
    a = b = 0; c = 0
    for x, y in gens:
        while x:
            if a == 0: a, b, x, y = x, y, 0, 0; break
            q = a // x; a, b, x, y = x, y, a - q * x, b - q * y
        c = gcd(c, abs(y))
    if a < 0: a, b = -a, -b
    if c and a: b %= c
    return a, b, c
# direction-based: tile kinds with ccw edge directions (deg); glue (tile, edge direction) -> (tile2, (i,j))
def tiling(tiles, glue):
    """tiles: list of (n, direction of ccw edge 0 in degrees); glue: (tile, edge) -> (tile2, (i,j)); edge2 = the edge of tile2 with opposite direction"""
    nb = {}
    for (t, r), (t2, off) in glue.items():
        n, a = tiles[t]; d = (a + r * 360 // n) % 360; m, b = tiles[t2]
        x = (d + 180 - b) % 360; assert x % (360 // m) == 0
        r2 = x // (360 // m)
        nb[(t, r)] = (t2, r2, off)
        back = (t, r, (-off[0], -off[1]))
        assert nb.get((t2, r2), back) == back; nb[(t2, r2)] = back
    for t, (n, a) in enumerate(tiles):
        for r in range(n): assert (t, r) in nb, (t, r)
    # vertices: go round
    seen = {}; V = 0; kinds = set()
    for t, (n, a) in enumerate(tiles):
        for r in range(n):
            if (t, r) in seen: continue
            V += 1; s = (t, r); ang = F(0); o = (0, 0); cyc = []
            while True:   # corner at the start of edge r of tile t; next tile clockwise over edge r
                seen[s] = V; m = tiles[s[0]][0]; ang += 180 - F(360, m); cyc.append(m)
                t2, r2, off = nb[s]; o = (o[0] + off[0], o[1] + off[1]); s = (t2, (r2 + 1) % tiles[t2][0])
                if s == (t, r): break
            assert ang == 360 and o == (0, 0), (ang, o); kinds.add(min(tuple((cyc[i:] + cyc[:i])[::e]) for i in range(len(cyc)) for e in (1, -1)))
    E = sum(n for n, _ in tiles) // 2
    assert V - E + len(tiles) == 0
    return tiles, nb, kinds
T = {}
T['3^6'] = tiling([(3, 0), (3, 60)], {(0, 0): (1, (0, -1)), (0, 1): (1, (0, 0)), (0, 2): (1, (-1, 0))})
T['4^4'] = tiling([(4, 0)], {(0, 0): (0, (0, -1)), (0, 1): (0, (1, 0))})
T['6^3'] = tiling([(6, 0)], {(0, 0): (0, (0, -1)), (0, 1): (0, (1, -1)), (0, 2): (0, (1, 0))})
T['4.8.8'] = tiling([(8, 0), (4, 45)], {(0, 0): (0, (0, -1)), (0, 2): (0, (1, 0)), (0, 1): (1, (1, -1)), (0, 3): (1, (1, 0)), (0, 5): (1, (0, 0)), (0, 7): (1, (0, -1))})
# 12-gon at 0 with 12-gons in directions 0,60,..: edge r has outward normal a+30r-90
T['3.12.12'] = tiling([(12, 90), (3, 60), (3, 0)], {(0, 0): (0, (1, 0)), (0, 2): (0, (0, 1)), (0, 4): (0, (-1, 1)),
   (0, 1): (1, (0, 0)), (0, 5): (1, (-1, 0)), (0, 9): (1, (0, -1)), (0, 3): (2, (0, 0)), (0, 7): (2, (0, -1)), (0, 11): (2, (1, -1))})
T['4.6.12'] = tiling([(12, 90), (4, 0), (4, 60), (4, 120), (6, 0), (6, 0)], {(0, 0): (1, (0, 0)), (0, 6): (1, (-1, 0)), (0, 2): (2, (0, 0)), (0, 8): (2, (0, -1)),
   (0, 4): (3, (0, 0)), (0, 10): (3, (1, -1)), (0, 1): (4, (0, 0)), (0, 5): (4, (-1, 0)), (0, 9): (4, (0, -1)), (0, 3): (5, (0, 0)), (0, 7): (5, (0, -1)), (0, 11): (5, (1, -1)),
   (4, 0): (1, (0, 0)), (4, 2): (3, (1, 0)), (4, 4): (2, (0, 0)), (5, 3): (1, (-1, 1)), (5, 5): (3, (0, 0)), (5, 1): (2, (0, 0))})
if __name__ == '__main__':
    for k, (t, nb, kinds) in T.items(): print(k, [n for n, _ in t], 'vertex types', kinds)
    for nm, m in S.items():
        size, adj = m['size'], m['adj']; res = {}
        for k, (tiles, nb, _) in T.items():
            if not {n for n, _ in tiles} <= set(size): continue
            pot = {}; best = (F(0), False)
            for i, (n, _) in enumerate(tiles):
                for f in range(len(size)):
                    if size[f] != n: continue
                    for a in range(n):
                        if (i, f, a) in pot: continue
                        pot[(i, f, a)] = (0, 0); st = [(i, f, a)]; gens = []; mem = [st[0]]
                        while st:
                            s = st.pop(); t, g, b = s; q = size[g]
                            for r in range(q):
                                h, j = adj[g][(b - r) % q]; t2, r2, off = nb[(t, r)]
                                if size[h] != tiles[t2][0]: continue
                                s2 = (t2, h, (j + r2) % size[h]); p = (pot[s][0] + off[0], pot[s][1] + off[1])
                                if s2 not in pot: pot[s2] = p; st.append(s2); mem.append(s2)
                                elif pot[s2] != p: gens.append((p[0] - pot[s2][0], p[1] - pot[s2][1]))
                        A, B, C = hnf(gens)
                        if A and C:
                            cov = set()
                            for s in mem:
                                x, y = pot[s]; w = x // A; cov.add((s[0], x - w * A, (y - w * B) % C))
                            v = F(len(cov), A * C * len(tiles)); best = max(best, (v, v == 1))
            res[k] = 'YES' if best[1] else ('hollow ' + str(best[0]) if best[0] else 'no')
        print(nm, res); YES += [nm] if 'YES' in res.values() else []
    print('plane rollers on one of these tilings:', YES)
    print('among them solids of Table 1:', [x for x in YES if x in T1])
