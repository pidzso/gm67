# Solids as face lists with exact coordinates for J35 and J36, tilings in Z[zeta12], states up to rotations of the solid (dart classes), rolling
# modulo the periods. Used by rollers_dart_classes.py, vertex36_second.py and dart_maps_first.py.
import sys, json
from fractions import Fraction as Fr
# ---------- number field Q(r2,r3): basis 1,r2,r3,r6
class Q:
    __slots__=('c',)
    def __init__(s,a=0,b=0,c=0,d=0): s.c=(Fr(a),Fr(b),Fr(c),Fr(d))
    def __add__(s,o): o=q(o); return Q(*[x+y for x,y in zip(s.c,o.c)])
    __radd__=__add__
    def __neg__(s): return Q(*[-x for x in s.c])
    def __sub__(s,o): return s+(-q(o))
    def __rsub__(s,o): return q(o)-s
    def __mul__(s,o):
        o=q(o); a,b,c,d=s.c; e,f,g,h=o.c
        return Q(a*e+2*b*f+3*c*g+6*d*h, a*f+b*e+3*c*h+3*d*g, a*g+c*e+2*b*h+2*d*f, a*h+d*e+b*g+c*f)
    __rmul__=__mul__
    def __eq__(s,o): return s.c==q(o).c
    def __hash__(s): return hash(s.c)
    def sign(s):
        if not any(s.c): return 0
        # exact: integer interval evaluation with 60 digits
        from math import isqrt
        N=10**60; iv=[(N,N)]+[(isqrt(k*N*N),isqrt(k*N*N)+1) for k in (2,3,6)]
        lo=sum(min(x*l,x*u) for x,(l,u) in zip(s.c,iv)); hi=sum(max(x*l,x*u) for x,(l,u) in zip(s.c,iv))
        assert lo>0 or hi<0; return 1 if lo>0 else -1
def q(x): return x if isinstance(x,Q) else Q(x)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum((x*y for x,y in zip(a,b)),Q())
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def check_solid(V,F):
    """exact: V coordinates, F vertex cycles ccw from outside. unit edges, equal angles, planar, strict convex, closed."""
    for f in F:
        n=len(f); p=[V[i] for i in f]; e=[sub(p[(i+1)%n],p[i]) for i in range(n)]
        assert all(dot(x,x)==1 for x in e)
        c=dot(e[0],e[1]); assert all(dot(e[i],e[(i+1)%n])==c for i in range(n))
        assert c=={3:Q(Fr(-1,2)),4:Q(0),6:Q(Fr(1,2))}[n]
        N=cross(e[0],e[1])
        for j,v in enumerate(V):
            s=dot(N,sub(v,p[0])).sign()
            assert (s==0) if j in f else (s<0), (f,j,s)
    solid(F)
    return True
def solid(F):
    """list of vertex cycles ccw from outside -> net: net[f][i]=(g,j) neighbour face and its edge index; edge i = (f[i],f[i+1])"""
    D={}
    for f,c in enumerate(F):
        for i in range(len(c)):
            k=(c[i],c[(i+1)%len(c)]); assert k not in D; D[k]=(f,i)
    net=[[D[(c[(i+1)%len(c)],c[i])] for i in range(len(c))] for c in F]
    nv=len({v for c in F for v in c}); assert nv-len(D)//2+len(F)==2
    return net
def cup(n,b,t,off,up=True):
    """cupola on 2n-gon b (list of ids, ccw from above), squares over edges off+2i"""
    F=[]; m=2*n; g=lambda i:b[(i+off)%m]
    F.append([t[i] for i in range(n)])
    for i in range(n):
        F.append([g(2*i),g(2*i+1),t[(i+1)%n],t[i]])
        F.append([g(2*i+1),g(2*i+2),t[(i+1)%n]])
    return F if up else [c[::-1] for c in F]
def rot(b,t,mm,off,up=True):
    """rotunda on decagon b: triangles over edges off+2i"""
    g=lambda i:b[(i+off)%10]; F=[[t[i] for i in range(5)]]
    for i in range(5):
        F.append([g(2*i),g(2*i+1),mm[i]])
        F.append([g(2*i+1),g(2*i+2),mm[(i+1)%5],t[(i+1)%5],mm[i]])
        F.append([mm[i],t[(i+1)%5],t[i]])
    return F if up else [c[::-1] for c in F]
def ids(p,n): return [p+str(i) for i in range(n)]
def elong(n,top,bot,offb):
    """prism belt 2n with a cap on top (squares/triangles at even edges) and a cap at the bottom shifted by offb"""
    m=2*n; U=ids('u',m); L=ids('l',m)
    F=[[L[i],L[(i+1)%m],U[(i+1)%m],U[i]] for i in range(m)]
    def cap(k,b,p,off,up):
        if k=='cup': return cup(n,b,ids(p,n),off,up)
        if k=='rot': return rot(b,ids(p,5),ids(p+'m',5),off,up)
        if k=='flat': return [b if up else b[::-1]]
    F+=cap(top,U,'t',0,True)+cap(bot,L,'s',offb,False)
    return F
FACES={
 'RCO':elong(4,'cup','cup',0),'J19':elong(4,'cup','flat',0),'J20':elong(5,'cup','flat',0),
 'J35':elong(3,'cup','cup',0),'J36':elong(3,'cup','cup',1),
 'J38':elong(5,'cup','cup',0),'J39':elong(5,'cup','cup',1),
 'J40':elong(5,'cup','rot',0),'J41':elong(5,'cup','rot',1)}
def cubocta():
    from itertools import product
    V=[v for v in product((-1,0,1),repeat=3) if sum(map(abs,v))==2]
    F=[]
    def face(n,k):
        f=[v for v in V if sum(a*b for a,b in zip(v,n))==k]
        c=[f[0]]; 
        while len(c)<len(f):
            for v in f:
                if v not in c and sum((a-b)**2 for a,b in zip(v,c[-1]))==2:
                    # orientation
                    x=c[-1]; e=[a-b for a,b in zip(v,x)]; cr=(x[1]*e[2]-x[2]*e[1],x[2]*e[0]-x[0]*e[2],x[0]*e[1]-x[1]*e[0])
                    if sum(a*b for a,b in zip(cr,n))>0: c.append(v);break
        F.append(c)
    for n in product((-1,1),repeat=3): face(n,2)
    for i in range(3):
        for s in (-1,1):
            n=[0,0,0]; n[i]=s; face(n,1)
    return F
FACES['cubo']=cubocta()
NET={k:solid(v) for k,v in FACES.items()}
def coarse(net,sizes):
    """dart classes: coarsest partition with size, next, twin (blocked when the twin face has a size outside `sizes`)"""
    D=[(f,i) for f in range(len(net)) for i in range(len(net[f])) if len(net[f]) in sizes]
    col={d:len(net[d[0]]) for d in D}
    while True:
        sig={}
        for f,i in D:
            g,j=net[f][i]
            sig[f,i]=(col[f,i],col[f,(i+1)%len(net[f])],col.get((g,j),-1))
        names={s:k for k,s in enumerate(sorted(set(sig.values())))}
        new={d:names[sig[d]] for d in D}
        if len(set(new.values()))==len(set(col.values())): return new
        col=new
def states(net,sizes):
    """classes with next/prev/twin tables: state on tile = class of dart on tile edge 0.
    physical orientation: tile edges ccw from above = face edges cw from outside, so dart on tile edge i is prev^i."""
    c=coarse(net,sizes); K=len(set(c.values())); size=[0]*K; prv=[0]*K; tw=[0]*K
    for (f,i),k in c.items():
        size[k]=len(net[f]); prv[k]=c[f,(i-1)%len(net[f])]; tw[k]=c.get(net[f][i],-1)
    return size,prv,tw
# ---------- plane
Z=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(-1,0,1,0),(0,-1,0,1)]
Z=Z+[tuple(-x for x in z) for z in Z]      # zeta^k, zeta^4=zeta^2-1
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def poly(n,p,k):
    s=12//n; P=[tuple(p)]
    for i in range(n-1): P.append(add(P[-1],Z[(k+i*s)%12]))
    assert add(P[-1],Z[(k+(n-1)*s)%12])==P[0]
    return P
def lat_coords(L,v):
    """v=x*L0+y*L1 rational, or None"""
    a,b=L
    for i in range(4):
        for j in range(i+1,4):
            d=a[i]*b[j]-a[j]*b[i]
            if d:
                x=Fr(v[i]*b[j]-v[j]*b[i],d); y=Fr(a[i]*v[j]-a[j]*v[i],d)
                return (x,y) if all(x*a[k]+y*b[k]==v[k] for k in range(4)) else None
class Tiling:
    def __init__(s,L,tiles):
        s.L=[tuple(x) for x in L]; s.T=[(n,poly(n,p,k),k) for n,p,k in tiles]
        a,b=s.L
        def cr(u,v): # exact cross product in Z[zeta12]: Im(conj(u) v) = A+B*sqrt3, times 2
            # zeta^k direction k*30deg: cross(z^i,z^j)=sin(30(j-i))
            S={0:(0,0),1:(1,0),2:(0,1),3:(2,0),-1:(-1,0),-2:(0,-1),-3:(-2,0)}
            A=B=0
            for i in range(4):
                for j in range(4):
                    x,y=S[j-i]; A+=u[i]*v[j]*x; B+=u[i]*v[j]*y
            return A,B
        s.cr=cr; s.verts={}; s.reps=[]
    def rep(s,p):
        """vertex class mod L: representative index and lattice shift"""
        for i,r in enumerate(s.reps):
            c=lat_coords(s.L,tuple(x-y for x,y in zip(p,r)))
            if c and c[0].denominator==1 and c[1].denominator==1: return i,(int(c[0]),int(c[1]))
        s.reps.append(p); return len(s.reps)-1,(0,0)
    def check(s):
        """exact: directed edges matched once, 12 sectors once at each vertex class, area = covolume. builds adjacency"""
        E={}; sect={}; area=[0,0]
        for t,(n,P,k) in enumerate(s.T):
            for i in range(n):
                v,sh=s.rep(P[i]); w=(k+i*(12//n))%12
                key=(v,w); assert key not in E,'edge twice'
                E[key]=(t,i,sh)
                ang={3:2,4:3,6:4,12:5}[n]
                for j in range(ang):
                    kk=(v,(w+j)%12); assert kk not in sect,'sector twice'; sect[kk]=t
            A,B={3:(0,1),4:(4,0)}[n]; area[0]+=A; area[1]+=B  # area times 4 : tri sqrt3, sq 4
        assert len(sect)==12*len(s.reps),'gap'
        c=s.cr(*s.L); assert (2*c[0],2*c[1])==tuple(area) or (-2*c[0],-2*c[1])==tuple(area),(c,area)
        s.adj=[]
        for t,(n,P,k) in enumerate(s.T):
            row=[]
            for i in range(n):
                v,sh=s.rep(P[(i+1)%n]); w=(k+i*(12//n)+6)%12
                assert (v,w) in E,'unmatched'
                u,j,sh2=E[v,w]
                row.append((u,j,(sh[0]-sh2[0],sh[1]-sh2[1])))  # neighbour tile u translated by this shift
            s.adj.append(row)
        return True
def hnf(vs):
    """basis of the subgroup of Z^2 generated by vs"""
    a=(0,0);b=0
    def red(rows):
        rows=[r for r in rows if r!=(0,0)]
        out=[]
        for c in (0,1):
            while True:
                nz=[r for r in rows if r[c]]
                if len(nz)<=1: break
                p=min(nz,key=lambda r:abs(r[c]))
                rows=[r if r is p else tuple(x-(r[c]//p[c])*y for x,y in zip(r,p)) for r in rows]
                rows=[r for r in rows if r!=(0,0)]
            if nz: out.append(nz[0]); rows=[r for r in rows if r is not nz[0]]
        return out
    return red(list(vs))
def components(T,net,sizes=(3,4)):
    """all components of the state graph modulo L with lifts: returns list of (H basis, coverage dict tile->set of cosets, full?)"""
    size,prv,tw=states(net,sizes); K=len(size)
    seen={}; res=[]
    for t0 in range(len(T.T)):
        for k0 in range(K):
            if size[k0]!=T.T[t0][0] or (t0,k0) in seen: continue
            pot={(t0,k0):(0,0)}; st=[(t0,k0)]; seen[t0,k0]=len(res); gens=[]
            while st:
                t,k=st.pop(); d=k; p=pot[t,k]
                for i in range(T.T[t][0]):
                    u,j,sh=T.adj[t][i]
                    if tw[d]>=0 and size[tw[d]]==T.T[u][0]:
                        e=tw[d]     # class of dart on edge j of u; dart on edge 0 = next^j = prev^(n-j)
                        for _ in range((T.T[u][0]-j)%T.T[u][0]): e=prv[e]
                        np=(p[0]+sh[0],p[1]+sh[1])
                        if (u,e) not in pot: pot[u,e]=np; seen[u,e]=len(res); st.append((u,e))
                        else:
                            o=pot[u,e]; gens.append((np[0]-o[0],np[1]-o[1]))
                    d=prv[d]
            H=hnf(gens); res.append((H,pot))
    return res
def full(T,H,pot):
    """does the lifted component meet every tile? H must have rank 2; returns (index, number of tile classes fully covered)"""
    if len(H)<2: return (None,len({t for t,_ in pot}),0)
    (a,b),(c,d)=H[0],H[1]; ix=abs(a*d-b*c)
    def coset(v):
        # reduce v modulo H (H triangular: H[1][0]==0)
        assert c==0
        k=v[0]//a; v=(v[0]-k*a,v[1]-k*b); return (v[0],v[1]%d if d>0 else v[1]%(-d))
    cov={}
    for (t,k),p in pot.items(): cov.setdefault(t,set()).add(coset(p))
    return ix,len(cov),sum(1 for x in cov.values() if len(x)==ix)
