# Second program for the uniform tilings 3^6, 4^4, 6^3, 4.8.8, 3.12.12, 4.6.12 (Propositions 4.1 and 4.3).
from uniform_second_lib import *
R=uniform(); NB={}
for k,v in R.items():
    if v: NB[k]=tiling(*v); print(k,sorted(len(x) for x in NB[k]))
T1="dodecahedron, truncated cube, truncated octahedron, rhombicuboctahedron,truncated cuboctahedron, snub cube, snub cube c, icosidodecahedron,truncated dodecahedron, truncated icosahedron, rhombicosidodecahedron,truncated icosidodecahedron, snub dodecahedron, snub dodecahedron c, J2, J4,J5, J6, J7, J9, J18, J19, J20, J21, J23, J24, J25, J32, J33, J34, J35, J36, J38, J39, J40, J41, J42,J43, J45, J45 c, J46, J46 c, J47, J47 c, J48, J48 c, J49, J52, J53, J55, J57, J58, J59, J60, J61,J63, J64, J66, J67, J68, J69, J70, J71, J72, J73, J74, J75, J76, J77, J78, J79, J80, J81, J82,J83, J91, J92, triangular prism, pentagonal prism, hexagonal prism, octagonal prism,decagonal prism, dodecagonal prism, pentagonal antiprism, octagonal antiprism,decagonal antiprism, dodecagonal antiprism"
T1=[x.strip() for x in T1.split(',')]; assert len(T1)==87
A=[]
for s in list(S):
    F=S[s]; sz=sorted(set(map(len,F))); us=[x for x in sz if x in(3,4,6,8,12)]
    res=[(k,round(b[0],3)) for k,nb in NB.items() if set(map(len,nb))<=set(sz) for b in [roll(nb,F)] if b[1]]
    # shape sets of a tiling using only shapes of us: outside the six 1-uniform ones iff us contains {3,4} or {3,6}
    only=not({3,4}<=set(us) or {3,6}<=set(us))
    if s in T1:
        if only: A.append(s)
        assert not res,(s,res)
    else: print('control/not in Table 1:',s,us,'rolls on',[r[0] for r in res])
print(len(A),'solids of Table 1 with neither {3,4} nor {3,6}:',A)
print('no solid of Table 1 rolls on the six tilings')
