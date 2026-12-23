"""catalogue_compare.py FIRST SECOND [perturb]: compares the outputs of the command sweep of catalogue_first (file FIRST) and of catalogue_second
(file SECOND). The two hands of a chiral solid may be exchanged between the programs, for each solid as a pair.
With the argument perturb one count of the first output is changed, as a control."""
import re, sys

A, B = {}, {}
for l in open(sys.argv[1]):
    if l.startswith('solid\t'):
        g = lambda k: int(re.search(r'\t' + k + r'=(\d+)', l)[1]); A[l.split('\t')[1]] = (g('compatible'), g('plane'), g('hollow'), g('band'), g('minPlaneK'), float(re.search(r'best=\S+=(\S+)', l)[1]))
for l in open(sys.argv[2]):
    m = re.match(r'(\S+)\s+compat\s+(\d+) plane\s+(\d+) hollow\s+(\d+) band\s+(\d+) bounded\s+\d+ k0 (\d+) best (\S+) ', l)
    if m: B[m[1]] = tuple(int(m[i]) for i in range(2, 7)) + (float(m[7]),)
bad = 0; sw = []
if sys.argv[3:] == ['perturb']: A['j18'] = A['j18'][:2] + (A['j18'][2] + 1,) + A['j18'][3:]
for n in A:
    if n.endswith('_mirror'): continue
    M = n + '_mirror'; a, b = [A[n]] + ([A[M]] if M in A else []), [B.get(n)] + ([B.get(M)] if M in A else [])
    if a == b: continue
    if a == b[::-1]: sw.append(n)
    else: bad += 1; print('DIFF', n, a, b)
print('solids', len(A), len(B), '; compared: compatible tilings, plane, hollow, band, smallest k of a plane roller, best coverage')
print('hands exchanged:', sw); print('differences', bad)
print('plane rollers (solid: smallest k):', {n: v[4] for n, v in A.items() if v[1]})
