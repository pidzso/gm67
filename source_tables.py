"""source_tables.py PAPER OUTPUT [OUTPUT ...]: compares the output of the command source of catalogue_first or catalogue_second with Tables 2, 3
and 4 of Baes et al., Rolling polyhedra on tessellations (FUN 2022). PAPER is the PDF of that article, or the text that this program
extracts from it (option: source_tables.py PAPER.pdf -text OUT.txt writes that text). Every difference is printed as DIFF.
With the last argument perturb one count of each output is changed, as a control."""
import re, sys, zlib


def pdftext(fn):
    data = open(fn, 'rb').read(); out = []; pos = 0
    tok = re.compile(rb'\((?:\\.|[^\\)])*\)|-?\d+\.?\d*|TJ|Tj|T\*|Td|TD|ET|\'')
    while True:
        i = data.find(b'stream', pos); j = data.find(b'endstream', i)
        if i < 0 or j < 0: break
        pos = j + 9
        if data[i - 3:i] == b'end': continue
        raw = data[i + 6:j].lstrip(b'\r\n')
        if len(raw) > 300000: continue
        try: s = zlib.decompressobj().decompress(raw)
        except zlib.error: continue
        if b'BT' not in s or len(s) > 400000: continue
        line = []
        for t in tok.finditer(s):
            g = t.group(0)
            if g.startswith(b'('): line.append(g[1:-1])
            elif g in (b'T*', b'ET', b"'"): line.append(b'\n')
            elif g in (b'Td', b'TD'): line.append(b' ')
            elif g not in (b'TJ', b'Tj') and float(g) < -250: line.append(b' ')
        txt = re.sub(rb'\\(\d{3})', lambda x: bytes([int(x.group(1), 8)]), b''.join(line))
        out.append(txt.replace(b'\\(', b'(').replace(b'\\)', b')').replace(b'\\\\', b'\\').decode('latin-1'))
    return '\n=====\n'.join(out).encode('ascii', 'replace').decode()


L = pdftext(sys.argv[1]) if sys.argv[1].endswith('.pdf') else open(sys.argv[1], encoding='utf-8', errors='replace').read()
if sys.argv[2] == '-text': open(sys.argv[3], 'w', encoding='ascii').write(L); sys.exit()
t2 = L[L.index('tetrahedronwith(36)'):L.index('Plane-roller polyhedra and tilings')]
t3 = L[L.index('tetrahedron (x7)'):L.index('Hollow-plane-roller polyhedra')]
t4 = L[L.index('tetrahedron (x35)'):L.index('Band-roller polyhedra')]
sol = lambda s: s.strip().replace(' chiral', '_c').replace(' ', '_')
tiling = lambda s: re.sub(r'[\s:^x.]', '', s)


def items(t):  # the items of a table are separated by the bullet character
    return [x.strip() for x in re.sub(r'Table \d.*', '', re.sub(r'\s+', ' ', t.replace('\x0f', '|'))).split('|') if x.strip()]


def counts(t):
    return {sol(n): int(c or 1) for it in items(t) for n, c in re.findall(r'([a-z][a-z0-9 ]*[a-z0-9])(?: ?\(x(\d+)\))?', it)}


P = {}
for it in items(t2):
    for q in re.findall(r'[a-z][a-z0-9 ]*?with[^a-z]*', it):
        n, r = q.split('with'); P.setdefault(sol(n), []).extend((tiling(a), b) for a, b in re.findall(r'(\([0-9:; ]+\)) ?(\d?)', r))
T3, T4 = counts(t3), counts(t4); bad = 0


def split(t):  # name of a tiling: number, vertex types, index
    m = re.match(r'(\S+) (\(.*?\))_?(\d*)', t); return tiling(m.group(2)), m.group(3)


per = sys.argv[-1] == 'perturb'
for fn in sys.argv[2:len(sys.argv) - per]:
    plane, H, B = {}, {}, {}
    for l in open(fn):
        f = l.rstrip('\n').split('\t')
        if f[0] == 'solid':
            c = dict(x.split('=') for x in f[2:6]); H[f[1]] = int(c['hollow']); B[f[1]] = int(c['band'])
            if f[6]: plane[f[1]] = [split(x) for x in f[6].split(' | ')]
    d0 = bad
    if per: k = max(H, key=H.get); H[k] -= 1
    for k in sorted(set(P) | set(plane)):
        a, b = sorted(P.get(k, [])), sorted(plane.get(k, []))
        if a != b: bad += 1; print('DIFF Table 2', k, 'article only', [x for x in a if x not in b], 'computed only', [x for x in b if x not in a])
    n = lambda D: sum(map(len, D.values())); s = lambda D: sum(D.values())
    print(fn.replace('\\', '/').split('/')[-1]); print('  Table 2, plane rollers: article', n(P), 'pairs, computed', n(plane))
    for name, d, M in (('Table 3, hollow-plane rollers', T3, H), ('Table 4, band rollers', T4, B)):
        print(' ', name + ': article', s(d), 'pairs, computed', s(M))
        for k in sorted(set(d) | {k for k, v in M.items() if v}):
            if d.get(k, 0) != M.get(k, 0): bad += 1; print('DIFF', name, k, 'article', d.get(k, 0), 'computed', M.get(k))
    print('  differences:', bad - d0)
sys.exit(bad > 0)
