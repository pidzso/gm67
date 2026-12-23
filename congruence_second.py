# Theorem D(a), second program: J57 with all landings on triangles and hexagons allowed, positions modulo m times the triangular lattice.
# Control: the truncated tetrahedron, a plane roller on triangle-hexagon tilings, meets every position.
import json
from collections import Counter
def adj(F):
    d={(f[k],f[(k+1)%len(f)]):[i,k] for i,f in enumerate(F) for k in range(len(f))}
    return [[d[f[(k+1)%len(f)],f[k]] for k in range(len(f))] for f in F]
N={k:adj(F) for k,F in json.load(open('solids/solids_combinatorial.json')).items() if k in ('j57','truncated_tetrahedron')}
u=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def orbits(A,m):
    ad=lambda a,b:((a[0]+b[0])%m,(a[1]+b[1])%m)
    def cyc(n,v,d):
        s=6//n; out=[]
        for i in range(n): out.append((v,(d+i*s)%6)); v=ad(v,u[(d+i*s)%6])
        return out
    # state (face f, tile as list start edge (v,d), with face edge r under tile edge 0)
    seen=set(); res=[]
    for f0 in range(len(A)):
        if len(A[f0]) not in (3,6): continue
        for x in range(m):
            for y in range(m):
                for d in range(6):
                    s0=(f0,(x,y),d)   # face edge 0 lies on tile edge starting at v, direction d; tile edge i carries face edge -i
                    if s0 in seen: continue
                    seen.add(s0); st=[s0]
                    for f,v,dd in st:
                        n=len(A[f])
                        for i,(w,e) in enumerate(cyc(n,v,dd)):
                            g,j=A[f][-i%n]
                            if len(A[g]) not in (3,6): continue
                            # reversed edge: starts at w+u_e, direction e+3, carries face edge j of g; edge 0 of g is tile edge index j further ccw
                            z=cyc(len(A[g]),ad(w,u[e]),(e+3)%6)[j%len(A[g])]
                            s2=(g,z[0],z[1])
                            if s2 not in seen: seen.add(s2); st.append(s2)
                    hexc=set(); tri=set()
                    for f,v,dd in st:
                        if len(A[f])==6: hexc.add(ad(v,u[(dd+1)%6]))
                        else: tri.add(frozenset(w for w,_ in cyc(3,v,dd)) if m>2 else (cyc(3,v,dd)[0] if dd%2==0 else None))
                    res.append((hexc,tri))
    return res
def alltri(m):
    ad=lambda a,b:((a[0]+b[0])%m,(a[1]+b[1])%m); P=[(x,y) for x in range(m) for y in range(m)]
    return {frozenset((p,ad(p,u[d]),ad(p,u[d+1]))) for p in P for d in (0,1)}, lambda p:{frozenset((p,ad(p,u[d]),ad(p,u[(d+1)%6]))) for d in range(6)}
for name in ('j57','truncated_tetrahedron'):
  A=N[name]
  for m in (3,4,6):
    TT,star=alltri(m); O=orbits(A,m); r=Counter()
    for h,t in O:
        cov=set().union(*(star(p) for p in h)) if h else set()
        r[(len(h),len(t),len(TT-t-cov))]+=1
    print(name,'mod',m,'triangles',len(TT),'orbits: (hexagon centres met, triangles met, triangles neither met nor under a met hexagon): count',dict(r))
