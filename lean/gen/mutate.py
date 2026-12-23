"""mutate.py: mutation tests, run from the Lean project root with the generated files present:  python R/gm67/gen/mutate.py [file ...]
Per file two changed copies are compiled and deleted again; the file itself is not changed.
A: one offset in the tiling is changed (an edge is glued to the wrong translate).
B: one roll in the first closed walk is changed, and one entry of the table of missed classes if the file has one."""
import sys, re, os, subprocess, time
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); con = sys.stdout
def compile_(name, src):
    p = os.path.join(D, 'Mut_%s.lean' % name); open(p, 'w', encoding='utf8', newline='\n').write(src); t = time.time()
    try: r = subprocess.run(['lake', 'env', 'lean', p], capture_output=True, creationflags=getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
    finally: os.remove(p)
    out = r.stdout.decode('utf8', 'replace'); err = len(re.findall(r': error', out))
    bad = re.findall(r"'GM67\.(\w+)' depends on axioms: \[[^\]]*sorryAx", out); ok = [x for x in re.findall(r"'GM67\.(\w+)' (?:depends|does)", out) if x not in bad]
    con.write('%s: exit %d, %d errors, %.0f s; broken: %s; unaffected: %s\n' % (name, r.returncode, err, time.time() - t, ', '.join(bad), ', '.join(ok))); con.flush()
for f in sys.argv[1:] or ['J45', 'J46', 'SnubCube', 'J55', 'J49', 'J36', 'J35', 'J18']:
    s = open(os.path.join(D, f + '.lean'), encoding='utf8').read()
    i = s.index(': Tiling := '); m = re.compile(r'\((\d+), (\d+), (-?\d+), (-?\d+)\)').search(s, i)
    new = '(%s, %s, %d, %s)' % (m[1], m[2], int(m[3]) + 1, m[4]); con.write('%s A: first tile, edge 0: %s -> %s\n' % (f, m[0], new)); a = s[:m.start()] + new + s[m.end():]
    compile_(f + '_A', a)
    m = re.compile(r'loop1 := \[\d+, (\d+)').search(s); new = (int(m[1]) + 1) % 3
    con.write('%s B: second roll of the first closed walk: %s -> %d' % (f, m[1], new)); b = s[:m.start(1)] + str(new) + s[m.end(1):]
    if ': List (List (List' in b and 'def missed_' in b:
        j = b.index('def missed_'); m = re.compile(r'\[\[\[?(\d+)|\[(\d+), ').search(b, j + 40); k = m.start(1) if m[1] else m.start(2); old = m[1] or m[2]
        b = b[:k] + str(int(old) + 1) + b[k + len(old):]; con.write('; first entry of the table: %s -> %d' % (old, int(old) + 1))
    con.write('\n'); compile_(f + '_B', b)
