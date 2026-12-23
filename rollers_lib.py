# Solids from coordinates, exact check of a periodic tiling, components of the rolling graph modulo the periods, tilings read from the
# figures of gm67.tex. Used by rollers_check.py, family_first.py and face_cycles.py.
import re,itertools,math,sys
import numpy as np
from collections import defaultdict,deque,Counter
from fractions import Fraction
from scipy.spatial import ConvexHull
R3=math.sqrt(3)
# ---------- exact plane vectors in basis 1,z,z^2,z^3 ; z^4=z^2-1
def mulz(v,k=1):
    for _ in range(k%12):
        a,b,c,d=v; v=(-d,a,b+d,c)
    return v
def add(u,v): return tuple(x+y for x,y in zip(u,v))
def sub(u,v): return tuple(x-y for x,y in zip(u,v))
def neg(u): return tuple(-x for x in u)
U=[mulz((1,0,0,0),k) for k in range(12)]
# ---------- solids
def faces(V):
    V=np.array(V,float); V=V-V.mean(0)
    h=ConvexHull(V); groups=[]
    for eq in h.equations:
        for g in groups:
            if np.abs(g-eq).max()<1e-6: break
        else: groups.append(eq)
    F=[]
    for eq in groups:
        n=eq[:3]; ix=[i for i in range(len(V)) if abs(V[i]@n+eq[3])<1e-6]
        c=V[ix].mean(0); a=V[ix[0]]-c; a/=np.linalg.norm(a); b=np.cross(n,a)
        ix.sort(key=lambda i: math.atan2((V[i]-c)@b,(V[i]-c)@a)) # ccw from outside
        L=[np.linalg.norm(V[ix[i]]-V[ix[i-1]]) for i in range(len(ix))]
        assert max(L)-min(L)<1e-6,(L)
        r=[np.linalg.norm(V[i]-c) for i in ix]; assert max(r)-min(r)<1e-6
        F.append(ix)
    ed={}
    for f,ix in enumerate(F):
        for i in range(len(ix)): 
            assert (ix[i],ix[(i+1)%len(ix)]) not in ed
            ed[(ix[i],ix[(i+1)%len(ix)])]=(f,i)
    N=[[ed[(ix[(i+1)%len(ix)],ix[i])] for i in range(len(ix))] for ix in F]
    assert len(V)-len(ed)//2+len(F)==2
    allL={round(np.linalg.norm(V[a]-V[b]),5) for a,b in ed}; assert len(allL)==1,allL
    return [len(x) for x in F],N
def poly(n,z,off): # unit n-gon, vertices at angles (j+off)*2pi/n
    r=.5/math.sin(math.pi/n); return [(r*math.cos((j+off)*2*math.pi/n),r*math.sin((j+off)*2*math.pi/n),z) for j in range(n)]
def cup_h(n): R=.5/math.sin(math.pi/(2*n)); r=.5/math.sin(math.pi/n); return math.sqrt(1-(r*r+R*R-2*r*R*math.cos(math.pi/(2*n)))),r,R
def cupcap(n,z,sg,par,shift=0.): # belt 2n-gon vertices at angle (j+shift)*pi/n ; squares on edges j=par mod 2
    h,r,R=cup_h(n); # top vertex above between: square on edge j..j+1 : top edge parallel -> top vertices at angles (j+1/2)pi/n -+ pi/n = (j-1/2),(j+3/2)
    return [(r*math.cos((par-.5+shift+2*k)*math.pi/n),r*math.sin((par-.5+shift+2*k)*math.pi/n),z+sg*h) for k in range(n)]
def rotcap(z,sg,par,shift=0.): # pentagonal rotunda, belt decagon, PENTAGONS on edges j=par mod 2
    ph=(1+5**.5)/2; ico=[]
    for a in (-1,1):
        for b in (-1,1):
            for c in (-1,1): ico.append((a/2,b*ph/2,c*ph*ph/2)); ico.append((b*ph/2,c*ph*ph/2,a/2)); ico.append((c*ph*ph/2,a/2,b*ph/2))
    for s in(-1,1): ico+= [(s*ph,0,0),(0,s*ph,0),(0,0,s*ph)]
    V=np.unique(np.round(np.array(ico),12),axis=0); assert len(V)==30
    # 5-fold axis: icosahedron vertex dir (0,1,ph) or (0,ph,1)
    for ax in [(0,1,ph),(0,ph,1)]:
        n=np.array(ax)/np.linalg.norm(ax); H=V@n
        if sum(abs(H)<1e-9)==10: break
    else: raise Exception
    a=V[[i for i in range(30) if abs(H[i])<1e-9][0]]; a=a/np.linalg.norm(a); b=np.cross(n,a)
    W=np.stack([V@a,V@b,H],1); W=W[H>1e-9]
    # edge between belt angle j*36 : hull neighbour pentagon where the level-1 vertices: pentagon has 1 apex on lower? find size by geometry
    low=W[W[:,2]<W[:,2].max()-1e-6]; # 5 vertices at the mid level
    # triangle on belt edge has apex mid-level vertex at the edge's mid-angle
    ang=math.degrees(math.atan2(low[0][1],low[0][0]))%72  # = (jt+1/2)*36
    jt=round(ang/36-.5)%2
    # pentagon parity currently 1-jt; rotate by (par-(1-jt)+shift)*36
    t=(par-(1-jt)+shift)*math.pi/5; c,s=math.cos(t),math.sin(t)
    return [(c*x-s*y,s*x+c*y,z+sg*w) for x,y,w in W]
def anti_h(m): r=.5/math.sin(math.pi/m); return math.sqrt(1-2*r*r*(1-math.cos(math.pi/m)))
def gyro(n,capU,capL,lowpar): # belt of 2n+2n triangles, p_j at j pi/n, q_j at (j+1/2) pi/n
    m=2*n; h=anti_h(m); V=poly(m,h/2,0)+poly(m,-h/2,.5)
    V+= cupcap(n,h/2,1,0) if capU=='c' else rotcap(h/2,1,0)
    V+= [] if capL is None else cupcap(n,-h/2,-1,lowpar,.5) if capL=='c' else rotcap(-h/2,-1,lowpar,.5)
    return faces(V)
def elong(n,capL,par,capU='c'): # belt of squares; ortho: par
    m=2*n; V=poly(m,.5,0)+poly(m,-.5,0)+(cupcap(n,.5,1,0) if capU=='c' else rotcap(.5,1,0))
    if capL=='c': V+=cupcap(n,-.5,-1,par)
    if capL=='r': V+=rotcap(-.5,-1,par)
    return faces(V)
def snub():
    t=1.8392867552141612; V=[]
    for p in itertools.permutations(range(3)):
        even=(p in[(0,1,2),(1,2,0),(2,0,1)])
        for s in itertools.product((1,-1),repeat=3):
            if (sum(x>0 for x in s)%2==1)!=even: continue
            base=[s[0]*1,s[1]/t,s[2]*t]; V.append([base[p[0]],base[p[1]],base[p[2]]])
    return faces(V)
def mirror(P):
    S,N=P; S2=S; N2=[]
    # reverse cyclic order: edge i -> n-1-i
    for f,n in enumerate(S): N2.append([ (N[f][n-1-i][0], S[N[f][n-1-i][0]]-1-N[f][n-1-i][1]) for i in range(n)])
    return S2,N2
def prism(n): return faces(poly(n,.5,0)+poly(n,-.5,0))
def augprism(n,which):
    V=poly(n,.5,0)+poly(n,-.5,0); ap=.5/math.tan(math.pi/n)+math.sqrt(.5)
    for j in which: a=(j+.5)*2*math.pi/n; V.append((ap*math.cos(a),ap*math.sin(a),0))
    return faces(V)
def rco():
    q=1+2**.5; return faces(sorted({p for s in itertools.product((1,-1),repeat=3) for p in itertools.permutations((s[0],s[1],s[2]*q))}))
def cubocta(): return faces(sorted({p for s in itertools.product((1,-1),repeat=2) for p in itertools.permutations((s[0],s[1],0))}))
# ---------- tilings: list of tiles, tile = vertex list ccw exact
def shape(n,o,k):
    v=[o]; s=12//n
    for i in range(n-1): v.append(add(v[-1],U[(k+s*i)%12]))
    return v,[(k+s*i)%12 for i in range(n)]
class Tiling:
    def __init__(s,tiles,A,B): # tiles (n,o,k)
        s.A,s.B=A,B; M=np.array([A,B],float).T
        s.sizes=[t[0] for t in tiles]; s.shapes=[shape(*t) for t in tiles]
        # reduce mod lattice: exact via 2 independent coordinates
        for i,j in itertools.combinations(range(4),2):
            D=A[i]*B[j]-A[j]*B[i]
            if D: s.ij=(i,j,D); break
        ed={}
        for t,(v,d) in enumerate(s.shapes):
            for i in range(len(v)):
                r,o=s.red(v[i]); key=(r,d[i])
                if key in ed: raise ValueError('edge twice')
                ed[key]=(t,i,o)
        s.N=[]
        for t,(v,d) in enumerate(s.shapes):
            row=[]
            for i in range(len(v)):
                w=v[(i+1)%len(v)]; r,o=s.red(w); k=(r,(d[i]+6)%12)
                if k not in ed: raise ValueError('edge unmatched')
                t2,i2,o2=ed[k]; row.append((t2,i2,(o[0]-o2[0],o[1]-o2[1])))
            s.N.append(row)
        sec=defaultdict(Counter); s.vt=defaultdict(list)
        for t,(v,d) in enumerate(s.shapes):
            n=len(v)
            for i in range(n):
                r,_=s.red(v[i]); a=6-12//n
                for q in range(a): sec[r][(d[i]+q)%12]+=1
                s.vt[r].append((d[i],n))
        for r in sec:
            if sec[r]!=Counter(range(12)): raise ValueError('vertex sectors')
        # area exact a+b sqrt3 (units: tri = sqrt3/4)
        ar=[Fraction(0),Fraction(0)]
        for n in s.sizes:
            if n==3: ar[1]+=Fraction(1,4)
            if n==4: ar[0]+=1
            if n==6: ar[1]+=Fraction(3,2)
        if s.det()!=tuple(ar) and s.det()!=(-ar[0],-ar[1]): raise ValueError('area')
        s.V=len(sec); s.types=Counter()
        for r,l in s.vt.items():
            c=[n for _,n in sorted(l)]; s.types[min(tuple(c[i:]+c[:i]) for i in range(len(c)))]+=1
    def det(s):
        def xy(v): # x=(p+q r3)/2..., exact pairs
            a,b,c,d=v; return ((Fraction(2*a+c,2),Fraction(b,2)),(Fraction(b+2*d,2),Fraction(c,2)))
        m=lambda p,q:(p[0]*q[0]+3*p[1]*q[1],p[0]*q[1]+p[1]*q[0])
        (x,y),(u,w)=xy(s.A),xy(s.B); p,q=m(x,w),m(y,u); return (p[0]-q[0],p[1]-q[1])
    def red(s,v):
        i,j,D=s.ij; A,B=s.A,s.B
        a=(v[i]*B[j]-v[j]*B[i])//D if D else 0; b=(A[i]*v[j]-A[j]*v[i])//D
        return tuple(v[k]-a*A[k]-b*B[k] for k in range(4)),(a,b)
def comps(P,T,allowed=None):
    """components of placements mod lattice; returns list of (size, tiles set, lattice gens)"""
    S,N=P; seen={}; out=[]
    F=defaultdict(list)
    for f,n in enumerate(S): F[n].append(f)
    for t0 in range(len(T.sizes)):
        n=T.sizes[t0]
        for f in F[n]:
            for i in range(n):
                if (t0,f,i) in seen: continue
                seen[(t0,f,i)]=(0,0); q=deque([(t0,f,i)]); comp=[(t0,f,i)]; gens=set()
                while q:
                    st=q.popleft(); t,g,a=st; o=seen[st]; m=T.sizes[t]
                    for j in range(m):
                        t2,j2,d=T.N[t][j]
                        g2,e2=N[g][(a-j)%m]; m2=T.sizes[t2]
                        if S[g2]!=m2: continue
                        s2=(t2,g2,(e2+j2)%m2); o2=(o[0]+d[0],o[1]+d[1])
                        if s2 not in seen: seen[s2]=o2; q.append(s2); comp.append(s2)
                        else:
                            w=seen[s2]; e=(o2[0]-w[0],o2[1]-w[1])
                            if e!=(0,0): gens.add(e)
                out.append((len(comp),{c[0] for c in comp},gens,[(c,seen[c]) for c in comp]))
    return out
def index(gens):
    g=0
    for a,b in itertools.combinations(gens,2): g=math.gcd(g,a[0]*b[1]-a[1]*b[0])
    return g
def coverage(c,T):
    """tiles met modulo M (exact): fraction, needs finite index"""
    ix=index(c[2]); 
    if not ix: return None
    # HNF of M
    G=[list(g) for g in c[2]]
    # brute: reduce by subgroup membership through quotient Z^2/M enumerated by BFS on (ix*Z^2 subset M)
    gen=[tuple(x%ix for x in g) for g in G]; H={(0,0)}; q=[(0,0)]
    while q:
        x=q.pop()
        for g in gen:
            y=((x[0]+g[0])%ix,(x[1]+g[1])%ix)
            if y not in H: H.add(y); q.append(y)
    def cl(o): return min(((o[0]+h[0])%ix,(o[1]+h[1])%ix) for h in H)
    met={(s[0],cl(o)) for s,o in c[3]}
    return Fraction(len(met),ix*len(T.sizes))
def report(P,T):
    best=None; r=0
    for c in comps(P,T):
        cv=coverage(c,T)
        key=(cv if cv is not None else -1,len(c[1]))
        if best is None or key>best[0]: best=(key,c[0],index(c[2]),len(c[1]))
    return best
def prod(a,b):
    e4=U[4]; T=[]
    for i in range(a):
        for j in range(b):
            o=add((i,0,0,0),tuple(j*x for x in e4))
            T.append((3,o,2)); T.append((3,o,0))
    # parallelogram o,o+1,o+1+z4,o+z4 : diagonal from o to o+z^2 ; triangles (o,o+1,o+z2) and (o,o+z2,o+z4)
    for i in range(a): T.append((4,add((i,0,0,0),tuple(b*x for x in e4)),0))
    for j in range(b): T.append((4,add((a,0,0,0),tuple(j*x for x in e4)),1))
    c=add((a,0,0,0),tuple(b*x for x in e4)); T.append((3,c,1)); T.append((3,add(c,U[1]),3+0))
    # rhombus c, c+z, c+z+z3, c+z3: triangles c,c+z,c+z3 (k=1) ; c+z,c+z+z3,c+z3 (k=3: c+z -> +z3 -> )
    return Tiling(T,add((a,0,0,0),U[1]),add(tuple(b*x for x in e4),U[3]))
def orbits(T):
    """orbits of vertices under all symmetries of the tiling: coarsest partition of the flags (tile, edge, end) compatible with the three flag moves"""
    F=[(t,i,s) for t,n in enumerate(T.sizes) for i in range(n) for s in (0,1)]
    m0=lambda f:(f[0],f[1],1-f[2])
    m1=lambda f:(f[0],(f[1]+(1 if f[2] else -1))%T.sizes[f[0]],1-f[2])
    def m2(f): t,i,_=T.N[f[0]][f[1]]; return (t,i,1-f[2])
    c={f:T.sizes[f[0]] for f in F}
    while True:
        k={f:(c[f],c[m0(f)],c[m1(f)],c[m2(f)]) for f in F}; ix={v:i for i,v in enumerate(sorted(set(k.values())))}
        if len(ix)==len(set(c.values())): break
        c={f:ix[k[f]] for f in F}
    par={x:x for x in set(c.values())}
    def r(x):
        while par[x]!=x: x=par[x]
        return x
    for f in F:
        for g in (m1(f),m2(f)): par[r(c[f])]=r(c[g])
    ty={}
    for t,(v,d) in enumerate(T.shapes):
        for i in range(len(v)):
            q=[n for _,n in sorted(T.vt[T.red(v[i])[0]])]; ty[r(c[t,i,0])]=min(tuple(w[j:]+w[:j]) for w in (q,q[::-1]) for j in range(len(q)))
    return len({r(x) for x in par}),Counter('.'.join(map(str,x)) for x in ty.values())
def fromfile(fn='tilings/theorem_A_tilings.txt'):
    """name -> (tiles (n, first vertex, direction), period, period)"""
    out={}
    for l in open(fn):
        if l[0]=='#': continue
        w=l.split(); assert w[1]=='LAT' and w[10]=='TILES'; tl=[]
        for x in w[11:]: n,p,k=x.split(':'); tl.append((int(n),tuple(map(int,p.split(','))),int(k)))
        out[w[0]]=(tl,tuple(map(int,w[2:6])),tuple(map(int,w[6:10])))
    return out
def fromtex():
    tx=open('gm67.tex',encoding='utf8').read()
    out=[]
    for pic in re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}',tx,re.S):
        tl=[]
        for L,n in (('T',3),('S',4),('H',6)):
            for g in re.findall(r'\\tiles'+L+r'\{(.*?)\}\n',pic): 
                for x in g.split(','):
                    a,b,c,d,k=map(int,x.split('/')); tl.append((n,(a,b,c,d),k%12))
        per=[tuple(map(int,re.findall(r'\{(-?\d+)\}',l))) for l in re.findall(r'\\period(.*)',pic)]
        out.append((tl,per[0][4:],per[1][4:]))
    return out
