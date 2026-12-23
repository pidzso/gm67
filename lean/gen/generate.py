"""generate.py [group ...]: writes the Lean files. Every file = prelude.lean (+ neg.lean) + data + theorems."""
import sys
from collections import deque
from model import *
L = load(); OUT = os.path.dirname(HERE)
# file: (note, tilings, solids, positive (theorem, solid, tiling), negative)
GROUPS = {
 'J45': ('J45, the gyroelongated square bicupola, both hands, on a tiling with 17 tiles per cell.', ['T17'], [('J45', 0), ('J45m', 'J45')], [('planeRoller_J45', ['J45', 'J45m'], ['T17', 'T17'])], []),
 'J46': ('J46, the gyroelongated pentagonal bicupola, both hands, on a tiling with 17 tiles per cell.', ['T17'], [('J46', 0), ('J46m', 'J46')], [('planeRoller_J46', ['J46', 'J46m'], ['T17', 'T17'])], []),
 'SnubCube': ('The snub cube, one hand on each of two tilings with 47 tiles per cell.', ['T47a', 'T47b'], [('snubCube', 0), ('snubCubem', 'snubCube')], [('planeRoller_snubCube', ['snubCube', 'snubCubem'], ['T47b', 'T47a'])], []),
 'J55': ('J55, the parabiaugmented hexagonal prism, on a tiling with 29 tiles per cell.', ['T29'], [('J55', 0)], [('planeRoller_J55', ['J55'], ['T29'])], []),
 'J49': ('J49, the augmented triangular prism, on a tiling with 69 tiles per cell.', ['T69'], [('J49', 0)], [('planeRoller_J49', ['J49'], ['T69'])], []),
 'J36': ('J36, the elongated triangular gyrobicupola, on a tiling with 87 tiles per cell, on which J35 is no plane roller.', ['T87'], [('J36', 0), ('J35', 0)], [('planeRoller_J36', ['J36'], ['T87'])], [('not_planeRoller_J35_T87', 'J35', 'T87')]),
 'J35': ('J35, the elongated triangular orthobicupola, on a tiling with 132 tiles per cell, on which J36 is no plane roller.', ['T132'], [('J35', 0), ('J36', 0)], [('planeRoller_J35', ['J35'], ['T132'])], [('not_planeRoller_J36_T132', 'J36', 'T132')]),
 'J18': ('J18, the elongated triangular cupola, on a tiling with 347 tiles per cell.', ['T347'], [('J18', 0)], [('planeRoller_J18', ['J18'], ['T347'])], []),
}
def wrap(items, ind='  '):
    s = ', '.join(items); out = []; line = ''
    for w in s.split(' '):
        if len(line) + len(w) > 112: out.append(line); line = ''
        line += (' ' if line else '') + w
    return ('\n' + ind).join(out + [line])
def closed(S, T, s, goals, bound=12):
    """shortest closed walks in the plane from state s with the translations in goals, each followed by its reverse."""
    par = {(s, (0, 0)): None}; Q = deque(par); left = {(s, g) for g in goals}
    while left:
        u = Q.popleft(); left.discard(u)
        for i, v, o in moves(S, T, u[0]):
            x = (v, add(u[1], o))
            if x not in par and max(map(abs, x[1])) <= bound: par[x] = (u, i); Q.append(x)
    R = []
    for g in goals:
        w = []; back = []; x = (s, g)
        while par[x]: x, i = par[x]; w.append(i); back.append(T[x[0][0]][i][1])
        R += [w[::-1], back]
    return R
def certificate(S, T):
    best = None
    s, pos, H, cov = next(c for c in components(S, T) if c[3] == 1); a, b, d = H
    starts = sorted(x for x in pos if x[0] == 0)[:12 if len(pos) < 500 else 1]
    for s in starts:
        loops = closed(S, T, s, [(a, b), (0, d)])
        if best is None or sum(map(len, loops)) < sum(map(len, best[1])): best = (s, loops)
    s, loops = best; want = {(t, x, y) for t in range(len(T)) for x in range(a) for y in range(d)}
    tour = []; u, o = s, (0, 0); want.discard((u[0],) + key(H, o))
    while want:                       # greedy: nearest class not yet met
        par = {(u, key(H, o)): None}; Q = deque(par); g = None
        while g is None:
            c = Q.popleft()
            for i, v, e in moves(S, T, c[0]):
                x = (v, key(H, add(c[1], e)))
                if x in par: continue
                par[x] = (c, i); Q.append(x)
                if (v[0],) + x[1] in want: g = x; break
        w = []; x = g
        while par[x]: x, i = par[x]; w.append(i); want.discard((x[0][0],) + x[1])
        tour += w[::-1]; u, o = g; want.discard((u[0],) + o)
    # separate re-run of the whole certificate
    def run(w):
        u, o = s, (0, 0); seen = {(u[0],) + key(H, o)}
        for i in w:
            v, e = next((v, e) for j, v, e in moves(S, T, u) if j == i); u, o = v, add(o, e); seen.add((u[0],) + key(H, o))
        return u, o, seen
    for w, g in zip(loops, ((a, b), (-a, -b), (0, d), (0, -d))): assert run(w)[:2] == (s, g)
    assert len(run(tour)[2]) == len(T)*a*d
    return s, H, loops, tour
def table(S, T):
    m = {}
    comps = [(pos, set(range(len(T))) - {k[0] for k in pos}) for _, pos, _, _ in components(S, T)]; left = list(range(len(comps))); names = []
    assert all(c[1] for c in comps)
    while left:
        t = max(range(len(T)), key=lambda t: sum(t in comps[i][1] for i in left)); names.append(t)
        for i in [i for i in left if t in comps[i][1]]:
            for k in comps[i][0]: m[k] = t
        left = [i for i in left if t not in comps[i][1]]
    return names, [[[m[t, f, r] for r in range(len(S[f]))] if len(S[f]) == len(T[t]) else [] for f in range(len(S))] for t in range(len(T))]
def sol(S): return wrap(['[' + ', '.join('(%d, %d)' % e for e in f) + ']' for f in S])
def til(T): return wrap(['[' + ', '.join('(%d, %d, %d, %d)' % e for e in f) + ']' for f in T])
def write(g):
    note, tn, sn, posi, nega = GROUPS[g]; pre = open(os.path.join(HERE, 'prelude.lean'), encoding='utf8').read()
    if nega: pre += open(os.path.join(HERE, 'neg.lean'), encoding='utf8').read()
    o = [pre, '/-! ### Data', note, 'Written by `gen/generate.py`; do not edit by hand. -/', '']; SS = {}; TT = {}
    for n, base in sn:
        S = SS[n] = mirror(SS[base]) if base else solid(n)
        o += ['/-- %s -/' % ('the mirror image of `%s`' % base if base else 'face structure'), 'def %s : Solid := ⟨[' % n, '  ' + sol(S) + ']⟩', '']
    for n in tn:
        A, B, T = L[n]; TT[n] = tiling(A, B, T); c = {k: sum(len(a) == k for a in TT[n]) for k in (3, 4, 6)}
        o += (['set_option maxHeartbeats 4000000 in'] if len(T) > 200 else []) + ['/-- %d tiles per cell: %d triangles, %d squares, %d hexagons -/' % (len(T), c[3], c[4], c[6]), 'def %s : Tiling := ⟨[' % n, '  ' + til(TT[n]) + ']⟩', '']
    thm = []
    for name, Ss, Ts in posi:
        for s, t in zip(Ss, Ts):
            st, H, loops, tour = certificate(SS[s], TT[t]); print(g, s, t, 'start', st, 'lattice', H, 'loops', [len(l) for l in loops], 'tour', len(tour), flush=True)
            o += ['/-- certificate for `%s` on `%s` -/' % (s, t), 'def cert_%s : Cert where' % s, '  start := ⟨%d, (0, 0), %d, %d⟩' % st, '  a := %d' % H[0], '  b := %d' % H[1], '  d := %d' % H[2]]
            for k, l in enumerate(loops): o += ['  loop%d := [%s]' % (k+1, wrap(map(str, l), '    '))]
            o += ['  tour := [%s]' % wrap(map(str, tour), '    '), '']
    for name, s, t in nega:
        names, tab = table(SS[s], TT[t]); print(g, s, t, 'no roller, missed classes named', names, flush=True)
        o += ['/-- for each tile class, face and rotation a tile class that `%s` never reaches on `%s` -/' % (s, t), 'def missed_%s : List (List (List ℕ)) := [' % s, '  ' + wrap(['[' + ', '.join('[' + ', '.join(map(str, r)) + ']' for r in f) + ']' for f in tab]) + ']', '']
    o += ['/-! ### Results -/', '', 'set_option maxRecDepth 100000', '']
    for n, base in sn:
        o += ['theorem valid_%s : %s.Valid := by decide +kernel' % (n, n), '']; thm += ['valid_' + n]
        if base: o += ['/-- the two solids are the two hands -/', 'theorem %s_eq : %s = %s.mirror := by decide +kernel' % (n, n, base), '']; thm += [n + '_eq']
    for n in tn: o += ['theorem valid_%s : %s.Valid := by decide +kernel' % (n, n), '']; thm += ['valid_' + n]
    for name, Ss, Ts in posi:
        pr = ['planeRoller_of_check cert_%s (by decide +kernel)' % s for s in Ss]
        o += ['theorem %s : %s :=' % (name, ' ∧ '.join('PlaneRoller %s %s' % x for x in zip(Ss, Ts))), '  ' + (pr[0] if len(pr) == 1 else '⟨' + ',\n    '.join(pr) + '⟩'), '']; thm += [name]
    for name, s, t in nega: o += ['theorem %s : ¬ PlaneRoller %s %s :=' % (name, s, t), '  not_planeRoller_of_missedB missed_%s (by decide +kernel)' % s, '']; thm += [name]
    o += ['end GM67', ''] + ['#print axioms GM67.' + t for t in ['planeRoller_of_check'] + (['not_planeRoller_of_missedB'] if nega else []) + thm]
    open(os.path.join(OUT, g + '.lean'), 'w', encoding='utf8', newline='\n').write('\n'.join(o) + '\n')
if __name__ == '__main__':
    for g in sys.argv[1:] or GROUPS: write(g)
