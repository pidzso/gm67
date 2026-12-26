# Used by family_second.py and dart_maps_second.py: exact Z[zeta12] geometry, solids as dart structures, torus tilings, periodic roller
import math, itertools, random
S3=math.sqrt(3)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mulz(a): return (-a[3],a[0],a[1]+a[3],a[2])
Z=[(1,0,0,0)]
for _ in range(11): Z.append(mulz(Z[-1]))
def scal(k,a): return tuple(k*x for x in a)
def fl(a):
    x=y=0.0
    for k in range(4):
        x+=a[k]*math.cos(math.pi*k/6); y+=a[k]*math.sin(math.pi*k/6)
    return x,y
# exact cross product of a,b in (1/2)(p+q sqrt3)... returned as (p,q) meaning (p+q*sqrt3)/2
SIN=[(0,0),(1,0),(0,1),(2,0),(0,1),(1,0),(0,0),(-1,0),(0,-1),(-2,0),(0,-1),(-1,0)]
def cross(a,b):
    p=q=0
    for i in range(4):
        for j in range(4):
            s=SIN[(j-i)%12]; p+=a[i]*b[j]*s[0]; q+=a[i]*b[j]*s[1]
    return p,q
class Lat:   # subgroup of Z^4 of rank 1 or 2, canonical reduction by echelon form, coordinates kept
    def __init__(s,gens):
        s.g=list(gens); rows=[(list(g),[int(i==k) for i in range(len(gens))]) for k,g in enumerate(gens)]
        s.piv=[]; done=[]
        col=0
        while rows and col<4:
            while True:
                nz=[r for r in rows if r[0][col]]
                if len(nz)<=1: break
                nz.sort(key=lambda r:abs(r[0][col])); p=nz[0]
                for r in nz[1:]:
                    f=r[0][col]//p[0][col]
                    for i in range(4): r[0][i]-=f*p[0][i]
                    for i in range(len(gens)): r[1][i]-=f*p[1][i]
            nz=[r for r in rows if r[0][col]]
            if nz:
                p=nz[0]; rows.remove(p)
                if p[0][col]<0: p=([-x for x in p[0]],[-x for x in p[1]])
                s.piv.append((col,tuple(p[0]),tuple(p[1])))
            col+=1
        assert len(s.piv)==len(gens)
    def red(s,x):   # returns canonical rep r and coefficient vector c with x=r+sum c_i g_i
        x=list(x); c=[0]*len(s.g)
        for col,p,co in s.piv:
            f=x[col]//p[col]
            if f:
                for i in range(4): x[i]-=f*p[i]
                for i in range(len(c)): c[i]+=f*co[i]
        return tuple(x),tuple(c)
def verts(v,d,n):  # polygon with first edge from v in direction d, ccw
    out=[v]; st=12//n
    for k in range(n-1): out.append(add(out[-1],Z[(d+k*st)%12]))
    return out
class Tiling:
    """tiles: list of (v,d,n); lat"""
    def __init__(s,lat,tiles):
        s.lat=lat; s.tiles=tiles; s.edge={}
        for t,(v,d,n) in enumerate(tiles):
            st=12//n
            for k,w in enumerate(verts(v,d,n)):
                r,c=lat.red(w); key=(r,(d+k*st)%12)
                assert key not in s.edge,"edge used twice"
                s.edge[key]=(t,k,c)
    def nb(s,t,k):  # neighbour over edge k: (tile, edge index, translation coefficient of the neighbour relative)
        v,d,n=s.tiles[t]; st=12//n; w=verts(v,d,n)[(k+1)%n]
        r,c=s.lat.red(w); key=(r,(d+k*st+6)%12)
        if key not in s.edge: return None
        t2,k2,c2=s.edge[key]
        return t2,k2,tuple(a-b for a,b in zip(c,c2))
    def check(s):  # exact: torus tiling
        for t,(v,d,n) in enumerate(s.tiles):
            for k in range(n): assert s.nb(t,k) is not None,"open edge"
        sec={}
        for (v,d,n) in s.tiles:
            st=12//n; w=(6-st)
            for k,p in enumerate(verts(v,d,n)):
                r,_=s.lat.red(p); m=sec.setdefault(r,[0]*12)
                for i in range(w): m[(d+k*st+i)%12]+=1
        assert all(x==1 for m in sec.values() for x in m),"sectors"
        p,q=cross(*s.lat.g)
        ns=sum(n==4 for _,_,n in s.tiles); nt=sum(n==3 for _,_,n in s.tiles)
        assert (abs(p),abs(q))in[(2*ns,0)] and nt==0 or (abs(p)==2*ns and 2*abs(q)==nt and p*q>=0) or (ns==0 and p==0 and 2*abs(q)==nt),("area",p,q,ns,nt)
        return True
    def stars(s):
        out={}
        for (v,d,n) in s.tiles:
            st=12//n
            for k,p in enumerate(verts(v,d,n)):
                r,_=s.lat.red(p); out.setdefault(r,[]).append(((d+k*st)%12,n))
        res={}
        for r,l in out.items():
            l.sort(); q=tuple(n for _,n in l)
            res[r]=min(tuple(q[i:]+q[:i]) for i in range(len(q)))
        return res
# ---------- solids
class Solid:
    def __init__(s,faces):  # faces: vertex cycles ccw from outside
        s.faces=[tuple(f) for f in faces]; s.d=[];idx={}
        for f,c in enumerate(s.faces):
            for i in range(len(c)):
                idx[(c[i],c[(i+1)%len(c)])]=len(s.d); s.d.append((f,i))
        base=[];b=0
        for c in s.faces: base.append(b); b+=len(c)
        s.size=[len(s.faces[f]) for f,i in s.d]
        s.next=[base[f]+(i+1)%len(s.faces[f]) for f,i in s.d]
        s.prev=[base[f]+(i-1)%len(s.faces[f]) for f,i in s.d]
        s.twin=[None]*len(s.d)
        for (a,b),k in idx.items(): s.twin[k]=idx[(b,a)]
        V=len({v for c in s.faces for v in c}); assert V-len(s.d)//2+len(s.faces)==2
        # coarsest dart classes
        c=list(s.size)
        while True:
            sig=[(c[k],c[s.next[k]],c[s.twin[k]]) for k in range(len(c))]
            m={x:i for i,x in enumerate(sorted(set(sig)))}; c2=[m[x] for x in sig]
            if len(set(c2))==len(set(c)): break
            c=c2
        s.cls=c2; s.ncls=len(set(c2))
        s.rep={}
        for k,x in enumerate(c2): s.rep.setdefault(x,k)
    def mirror(s): return Solid([f[::-1] for f in s.faces])
    def counts(s):
        r={}
        for f in s.faces: r[len(f)]=r.get(len(f),0)+1
        return r
def hullfaces(P):  # P float points, unit-edge regular faces, big margins
    n=len(P);F={}
    def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    def sb(a,b): return tuple(x-y for x,y in zip(a,b))
    def dt(a,b): return sum(x*y for x,y in zip(a,b))
    for i,j,k in itertools.combinations(range(n),3):
        N=cr(sb(P[j],P[i]),sb(P[k],P[i])); L=math.sqrt(dt(N,N))
        if L<1e-6: continue
        N=tuple(x/L for x in N); ds=[dt(N,sb(p,P[i])) for p in P]
        if min(ds)<-1e-6 and max(ds)>1e-6: continue
        if max(ds)>1e-6: N=tuple(-x for x in N); ds=[-x for x in ds]
        on=[q for q in range(n) if abs(ds[q])<1e-6]
        assert all(ds[q]<-1e-3 for q in range(n) if q not in on)
        key=tuple(on)
        if key in F: continue
        c=tuple(sum(P[q][a] for q in on)/len(on) for a in range(3))
        e1=sb(P[on[0]],c); e2=cr(N,e1)
        F[key]=tuple(sorted(on,key=lambda q:math.atan2(dt(sb(P[q],c),e2),dt(sb(P[q],c),e1))))
    for f in F.values():
        for a,b in zip(f,f[1:]+f[:1]): 
            dd=dt(sb(P[a],P[b]),sb(P[a],P[b])); assert abs(dd-1)<1e-6,dd
    return list(F.values())
def ring(n,r,z,ph): return [(r*math.cos(2*math.pi*(k+ph)/n),r*math.sin(2*math.pi*(k+ph)/n),z) for k in range(n)]
def rad(n): return 0.5/math.sin(math.pi/n)
def coords():
    P={}
    q=(1+math.sqrt(2))/2
    P['RCO']=[(a*x,b*y,c*z) for (x,y,z) in [(q,.5,.5),(.5,q,.5),(.5,.5,q)] for a in(1,-1) for b in(1,-1) for c in(1,-1)]
    def cup(n,z,s,ph=0.0): # cupola: 2n-ring at z (vertex phases k+1/2), n-ring; edges of n-ring parallel to 2n-ring edges at angle 0
        r=rad(n); R=rad(2*n); h=math.sqrt(1-(R*math.cos(math.pi/(2*n))-r*math.cos(math.pi/n))**2)
        return ring(n,r,z+s*h,.5+ph)
    def rot(z,s,ph=0.0): # rotunda on a 10-ring (phase 1/2): top pentagon edge normal direction = direction of base triangle
        # layers of the icosidodecahedron between equatorial decagon and pentagon
        g=(1+math.sqrt(5))/2; r=rad(5); r2=r*g
        h1=math.sqrt(g*g-r*r) if g*g>r*r else 0   # |v|=g for every vertex
        h2=math.sqrt(g*g-r2*r2)
        return ring(5,r,z+s*h1,.5+ph)+ring(5,r2,z+s*h2,ph)
    def belt(n,z): return ring(2*n,rad(2*n),z,.5)
    P['J19']=belt(4,0)+belt(4,1)+cup(4,1,1)
    P['J20']=belt(5,0)+belt(5,1)+cup(5,1,1)
    P['J38']=belt(5,0)+belt(5,1)+cup(5,1,1)+cup(5,0,-1)
    P['J39']=belt(5,0)+belt(5,1)+cup(5,1,1)+cup(5,0,-1,.5)
    P['J40']=belt(5,0)+belt(5,1)+cup(5,1,1)+rot(0,-1)       # ortho: end pentagons aligned
    P['J41']=belt(5,0)+belt(5,1)+cup(5,1,1)+rot(0,-1,.5)    # gyro
    P['J21']=belt(5,0)+belt(5,1)+rot(1,1)
    P['J42']=belt(5,0)+belt(5,1)+rot(1,1)+rot(0,-1)
    P['J43']=belt(5,0)+belt(5,1)+rot(1,1)+rot(0,-1,.5)
    P['prism']=ring(3,rad(3),0,0)+ring(3,rad(3),1,0)
    P['J7']=P['prism']+[(0,0,1+math.sqrt(1-rad(3)**2))]
    P['J9']=ring(5,rad(5),0,0)+ring(5,rad(5),1,0)+[(0,0,1+math.sqrt(1-rad(5)**2))]
    P['cubo']=[p for a in(1,-1) for b in(1,-1) for p in[(a/2**.5,b/2**.5,0),(a/2**.5,0,b/2**.5),(0,a/2**.5,b/2**.5)]]
    # 'snub': even permutations of (+-1,+-1/t,+-t) with an even number of plus signs, odd permutations with an odd number: the mirror image of the hand H of Section 2.1; 'snub_m' in solids() is H
    t=1.0
    for _ in range(200): t=(t*t+t+1)**(1/3)
    pts=[]
    ev=[(0,1,2),(1,2,0),(2,0,1)]
    for pr in itertools.permutations(range(3)):
        for sg in itertools.product((1,-1),repeat=3):
            plus=sum(x==1 for x in sg)
            if (pr in ev)==(plus%2==0):
                c=(1,1/t,t); pts.append(tuple(sg[i]*c[pr[i]] for i in range(3)))
    m=min(math.dist(pts[0],p) for p in pts[1:]); P['snub']=[tuple(x/m for x in p) for p in pts]
    return P
def solids():
    out={k:Solid(hullfaces(p)) for k,p in coords().items()}
    out['snub_m']=out['snub'].mirror()
    return out
# ---------- rolling (physical orientation: from above the floor face is seen reversed)
def moves(S,T,t,c):
    """state (tile t, class c of the dart lying on tile edge 0). yields (edge,t2,c2,shift)"""
    v,d,n=T.tiles[t]; k=S.rep[c]
    for i in range(n):
        x=T.nb(t,i)
        if x is not None:
            t2,j,sh=x; e=S.twin[k]; n2=T.tiles[t2][2]
            if S.size[e]==n2:
                for _ in range(j): e=S.next[e]   # going back from edge j to edge 0: inverse of prev
                yield i,t2,S.cls[e],sh
        k=S.prev[k]
def hnf2(vs):
    vs=[list(v) for v in vs if any(v)]; out=[]
    for col in range(2):
        while True:
            nz=[v for v in vs if v[col]]
            if len(nz)<=1: break
            nz.sort(key=lambda v:abs(v[col])); p=nz[0]
            for v in nz[1:]:
                f=v[col]//p[col]; v[0]-=f*p[0]; v[1]-=f*p[1]
        nz=[v for v in vs if v[col]]
        if nz: out.append(tuple(nz[0])); vs=[v for v in vs if v is not nz[0] and any(v)]
        else: out.append(None)
    return out
def rolls_over(S,T):
    """exact: best fraction of tiles (density) met by one component on the torus tiling T; returns list of (cov classes*index) """
    best=(0,1); seen={}
    full=len(T.tiles)
    for t0 in range(full):
        for c0 in range(S.ncls):
            if S.size[S.rep[c0]]!=T.tiles[t0][2] or (t0,c0) in seen: continue
            off={(t0,c0):(0,0)}; st=[(t0,c0)]; cyc=[]
            while st:
                s=st.pop(); o=off[s]
                for _,t2,c2,sh in moves(S,T,*s):
                    o2=(o[0]+sh[0],o[1]+sh[1])
                    if (t2,c2) in off:
                        q=off[(t2,c2)]; z=(o2[0]-q[0],o2[1]-q[1])
                        if z!=(0,0) and z not in cyc: cyc.append(z)
                    else: off[(t2,c2)]=o2; st.append((t2,c2))
            seen.update(off)
            H=hnf2(cyc)
            if H[0] is None or H[1] is None: continue
            idx=abs(H[0][0]*H[1][1]); 
            def rd(o):
                f=o[0]//H[0][0]; a=(o[0]-f*H[0][0],o[1]-f*H[0][1]); g=a[1]//H[1][1]; return (a[0],a[1]-g*H[1][1])
            cov={(t,rd(o)) for (t,c),o in off.items()}
            f=(len(cov),full*idx)
            if f[0]*best[1]>best[0]*f[1]: best=f
    return best
def prod(a,b):
    L=Lat([add(scal(a,Z[0]),Z[1]),add(scal(b,Z[4]),Z[3])]); ti=[];lab=[]
    for j in range(b):
        for i in range(a):
            p=add(scal(i,Z[0]),scal(j,Z[4]))
            # rhombus p, p+1, p+1+z4, p+z4 with 60-degree corner at p+1: diagonal from p+z4... p+1 to p+z4 has length sqrt3; short diagonal p to p+1+z4
            ti.append((p,0,3)); lab.append(('T',j,i,0)); ti.append((p,2,3)); lab.append(('T',j,i,1))
    for i in range(a): ti.append((add(scal(i,Z[0]),scal(b,Z[4])),0,4)); lab.append(('H',i))
    for j in range(b): ti.append((add(scal(a,Z[0]),scal(j,Z[4])),1,4)); lab.append(('W',j))
    c=add(scal(a,Z[0]),scal(b,Z[4])); ti.append((c,1,3)); ti.append((add(c,Z[1]),3,3)); lab+= [('c',0),('c',1)]
    return Tiling(L,ti),lab
