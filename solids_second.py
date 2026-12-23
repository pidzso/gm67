# Second construction of the solids (coordinates -> hull -> combinatorial faces). Output solids/solids_second.json
# face = list of [nbr face, nbr edge]; edges in counterclockwise order seen from INSIDE (= from above when the solid stands on the face)
import numpy as np, json, itertools, sys
from math import pi, sin, cos, tan, sqrt
from scipy.spatial import ConvexHull
from scipy.optimize import least_squares
phi=(1+sqrt(5))/2
def ng(n,z=0.,ph=0.):
    r=1/(2*sin(pi/n)); return [(r*cos(ph+2*pi*k/n),r*sin(ph+2*pi*k/n),z) for k in range(n)]
def rotz(P,a):
    P=np.array(P); c,s=cos(a),sin(a); return P@np.array([[c,s,0],[-s,c,0],[0,0,1]])
def faces_of(P):
    P=np.array(P,float); h=ConvexHull(P,qhull_options='Qt'); cen=P.mean(0)
    pl={}
    for eq,s in zip(h.equations,h.simplices):
        for k in pl:
            if np.allclose(k,eq,atol=1e-6): pl[k].update(s); break
        else: pl[tuple(eq)]=set(s)
    F=[]
    used=set()
    for eq,_ in pl.items():
        vs=[i for i in range(len(P)) if abs(P[i]@np.array(eq[:3])+eq[3])<1e-6]
        used|=set(vs); n=-np.array(eq[:3])  # inward normal
        c=P[vs].mean(0); a=P[vs[0]]-c; a/=np.linalg.norm(a); b=np.cross(n,a)
        v0=vs[0]; vs.sort(key=lambda i: np.arctan2((P[i]-c)@b,(P[i]-c)@a)%(2*pi) if i!=v0 else 0)
        L=[np.linalg.norm(P[vs[i]]-P[vs[(i+1)%len(vs)]]) for i in range(len(vs))]
        R=[np.linalg.norm(P[i]-c) for i in vs]
        assert max(L)-1<1e-6 and 1-min(L)<1e-6 and max(R)-min(R)<1e-6, (len(vs),L)
        F.append(vs)
    assert len(used)==len(P), 'vertex not on hull'
    E={}
    for f,vs in enumerate(F):
        for i in range(len(vs)):
            e=(vs[i],vs[(i+1)%len(vs)]); assert e not in E; E[e]=(f,i)
    out=[[list(E[(vs[(i+1)%len(vs)],vs[i])]) for i in range(len(vs))] for vs in F]
    assert len(P)-len(E)//2+len(F)==2
    return out
def scale(P):
    P=np.array(P,float); D=np.linalg.norm(P[:,None]-P[None],axis=2); D[D<1e-9]=9e9
    return P/D.min()
def signs(v): return set(itertools.product(*[(x,-x) if x else (0.,) for x in v]))
def allperm(v,even=False):
    S=set()
    for p in itertools.permutations(range(3)):
        inv=sum(p[i]>p[j] for i in range(3) for j in range(i))
        if even and inv%2: continue
        S|=signs([v[i] for i in p])
    return sorted(S)
def cupola(n,up=1,z=0.,rot=0.):   # top vertices only; base 2n-gon phase pi/2n; squares at even base edges when rot=0
    h=sqrt(1-(1/(2*tan(pi/2/n))-1/(2*tan(pi/n)))**2)
    return [tuple(p) for p in rotz(ng(n,z+up*h,pi/n),rot)]
def base(m,z=0.): return ng(m,z,pi/m)
S={}
def ori(P):  # choose the parity compatible with the axes of ico
    P=np.array(P)
    for Q in (P,P[:,[1,0,2]]):
        if all(sum(Q@v>max(Q@v)-1e-6)%5==0 for v in ico): return Q
    raise ValueError
S['triangular prism']=ng(3)+ng(3,1.)
for n,nm in ((5,'pentagonal'),(6,'hexagonal'),(8,'octagonal'),(10,'decagonal'),(12,'dodecagonal')): S[nm+' prism']=ng(n)+ng(n,1.)
def antih(n): return sqrt(1-1/(4*cos(pi/2/n)**2))
for n,nm in ((4,'square'),(5,'pentagonal'),(6,'hexagonal'),(8,'octagonal'),(10,'decagonal'),(12,'dodecagonal')): S[nm+' antiprism']=ng(n)+ng(n,antih(n),pi/n)
s2=sqrt(2)
S['cube']=ng(4)+ng(4,1.)
S['octahedron']=scale(allperm((1,0,0)))
ico=scale(allperm((0,1,phi),True)); S['icosahedron']=ico
dod=ori(scale(list(signs((1,1,1)))+allperm((0,1/phi,phi),True))); S['dodecahedron']=dod
S['cuboctahedron']=scale(allperm((1,1,0)))
tc=scale(allperm((s2-1,1,1))); S['truncated cube']=tc
S['truncated octahedron']=scale(allperm((0,1,2)))
S['rhombicuboctahedron']=scale(allperm((1,1,1+s2)))
S['truncated cuboctahedron']=scale(allperm((1,1+s2,1+2*s2)))
r=np.roots([1,-1,-1,-1]); t=[x.real for x in r if abs(x.imag)<1e-9][0]
sc=[]
for p in itertools.permutations(range(3)):
    inv=sum(p[i]>p[j] for i in range(3) for j in range(i))%2
    for sg in itertools.product((1,-1),repeat=3):
        if (sg.count(-1)%2)==inv: v=(1.,1/t,t); sc.append([sg[i]*v[p[i]] for i in range(3)])
S['snub cube']=scale(sc)
ido=ori(scale(allperm((0,0,2*phi),True)+allperm((1,phi,phi**2),True))); S['icosidodecahedron']=ido
td=ori(scale(allperm((0,1/phi,2+phi),True)+allperm((1/phi,phi,2*phi),True)+allperm((phi,2,phi+1),True))); S['truncated dodecahedron']=td
S['truncated icosahedron']=scale(allperm((0,1,3*phi),True)+allperm((1,2+phi,2*phi),True)+allperm((phi,2,phi**3),True))
rid=ori(scale(allperm((1,1,phi**3),True)+allperm((phi**2,phi,2*phi),True)+allperm((2+phi,0,phi**2),True))); S['rhombicosidodecahedron']=rid
S['truncated icosidodecahedron']=scale(allperm((1/phi,1/phi,3+phi),True)+allperm((2/phi,phi,1+2*phi),True)+allperm((1/phi,phi**2,3*phi-1),True)+allperm((2*phi-1,2,2+phi),True)+allperm((phi,3,2*phi),True))
# snub dodecahedron: orbit of a point under the icosahedral rotation group, solved numerically
def icorot():
    A=ico; G=[]
    nb=lambda i:[j for j in range(12) if abs(np.linalg.norm(A[i]-A[j])-1)<1e-6]
    a=0;b=nb(0)[0]; M0=np.array([A[a],A[b],np.cross(A[a],A[b])]).T
    for i in range(12):
        for j in nb(i): G.append(np.array([A[i],A[j],np.cross(A[i],A[j])]).T@np.linalg.inv(M0))
    return G
G=icorot()
def sd():
    a5=ico[0]/np.linalg.norm(ico[0]); i=[j for j in range(12) if abs(np.linalg.norm(ico[0]-ico[j])-1)<1e-6]
    a2=(ico[0]+ico[i[0]]); a2/=np.linalg.norm(a2)
    k=[j for j in i if abs(np.linalg.norm(ico[i[0]]-ico[j])-1)<1e-6][0]
    a3=ico[0]+ico[i[0]]+ico[k]; a3/=np.linalg.norm(a3)
    def R(ax,an):
        K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]]); return np.eye(3)+sin(an)*K+(1-cos(an))*K@K
    f=lambda x:[np.linalg.norm(x-R(a5,2*pi/5)@x)-1,np.linalg.norm(x-R(a3,2*pi/3)@x)-1,np.linalg.norm(x-R(a2,pi)@x)-1]
    s=least_squares(f,2.1*(a5+a2+a3)/3+np.array([.01,.02,.03]),xtol=1e-15,ftol=1e-15,gtol=1e-15)
    assert max(map(abs,s.fun))<1e-9; return np.array([g@s.x for g in G])
S['snub dodecahedron']=sd()
# pyramids
ph_=lambda n: sqrt(1-1/(4*sin(pi/n)**2))
J=lambda k,P: S.__setitem__('J%d'%k,P)
apex=lambda n,z=0.,u=1:[(0,0,z+u*ph_(n))]
J(1,ng(4)+apex(4)); J(2,ng(5)+apex(5)); J(3,base(6)+cupola(3)); J(4,base(8)+cupola(4)); J(5,base(10)+cupola(5))
# rotunda: icosidodecahedron with 5-fold axis up
def align(P,ax):
    ax=np.array(ax)/np.linalg.norm(ax); x=np.cross(ax,[1,.3,.2]); x/=np.linalg.norm(x); y=np.cross(ax,x)
    return np.array(P)@np.array([x,y,ax]).T
rr=align(ido,ico[0]); eq=[p for p in rr if abs(p[2])<1e-6]; assert len(eq)==10
a=np.arctan2(eq[0][1],eq[0][0]); rr=rotz(rr,pi/10-a)
top=max(p[2] for p in rr); T=[p for p in rr if p[2]>top-1e-6]
a=np.arctan2(T[0][1],T[0][0]); m=round((pi/5-a)/(pi/5))
if (round((a-pi/5)/(pi/5)))%2: rr=rotz(rr,pi/5)
T=[p for p in rr if p[2]>top-1e-6]; a=np.arctan2(T[0][1],T[0][0]); assert abs(((a-pi/5)/(2*pi/5))-round((a-pi/5)/(2*pi/5)))<1e-6  # top pentagon aligned with that of cupola(5)
def rotunda(up=1,z=0.,rot=0.): return [(p[0],p[1],z+up*p[2]) for p in rotz([p for p in rr if p[2]>1e-6],rot)]
J(6,base(10)+rotunda())
J(7,ng(3)+ng(3,-1.)+apex(3)); J(8,ng(4)+ng(4,-1.)+apex(4)); J(9,ng(5)+ng(5,-1.)+apex(5))
J(10,ng(4)+ng(4,-antih(4),pi/4)+apex(4)); J(11,ng(5)+ng(5,-antih(5),pi/5)+apex(5))
J(14,ng(3)+ng(3,-1.)+apex(3)+apex(3,-1.,-1)); J(15,ng(4)+ng(4,-1.)+apex(4)+apex(4,-1.,-1)); J(16,ng(5)+ng(5,-1.)+apex(5)+apex(5,-1.,-1))
halves={'c3':(6,lambda u,z,r:cupola(3,u,z,r)),'c4':(8,lambda u,z,r:cupola(4,u,z,r)),'c5':(10,lambda u,z,r:cupola(5,u,z,r)),'r':(10,rotunda)}
def lone(k,h,el=0,gy=0):
    m,f=halves[h]
    if el: J(k,base(m)+base(m,-1.)+f(1,0.,0.))
    if gy: J(k,base(m)+[tuple(p) for p in rotz(base(m,-antih(m)),pi/m)]+f(1,0.,0.))
lone(18,'c3',1);lone(19,'c4',1);lone(20,'c5',1);lone(21,'r',1)
lone(22,'c3',0,1);lone(23,'c4',0,1);lone(24,'c5',0,1);lone(25,'r',0,1)
def two(k,h1,h2,gyro,el=0):
    m,f=halves[h1]; g=halves[h2][1]; r=2*pi/m if gyro else 0.
    if el==0: J(k,base(m)+f(1,0.,0.)+g(-1,0.,r))
    if el==1: J(k,base(m)+base(m,-1.)+f(1,0.,0.)+g(-1,-1.,r))
    if el==2: J(k,base(m)+[tuple(p) for p in rotz(base(m,-antih(m)),pi/m)]+f(1,0.,0.)+g(-1,-antih(m),pi/m))
two(27,'c3','c3',0);two(28,'c4','c4',0);two(29,'c4','c4',1);two(30,'c5','c5',0);two(31,'c5','c5',1);two(32,'c5','r',0);two(33,'c5','r',1);two(34,'r','r',0)
two(35,'c3','c3',0,1);two(36,'c3','c3',1,1);two(37,'c4','c4',1,1);two(38,'c5','c5',0,1);two(39,'c5','c5',1,1);two(40,'c5','r',0,1);two(41,'c5','r',1,1);two(42,'r','r',0,1);two(43,'r','r',1,1)
two(44,'c3','c3',0,2);two(45,'c4','c4',0,2);two(46,'c5','c5',0,2);two(47,'c5','r',0,2);two(48,'r','r',0,2)
# J26 gyrobifastigium
q=sqrt(3)/2; J(26,[(x,y,0) for x in(.5,-.5) for y in(.5,-.5)]+[(x,0,q) for x in(.5,-.5)]+[(0,y,-q) for y in(.5,-.5)])
def augprism(k,n,sides):
    P=ng(n)+ng(n,1.); ap=1/(2*tan(pi/n))+ph_(4)
    J(k,P+[(ap*cos(pi/n+2*pi*i/n),ap*sin(pi/n+2*pi*i/n),.5) for i in sides])
augprism(49,3,[0]);augprism(50,3,[0,1]);augprism(52,5,[0]);augprism(53,5,[0,2]);augprism(55,6,[0,3]);augprism(56,6,[0,2]);augprism(57,6,[0,2,4]);augprism(54,6,[0])
# axes of the dodecahedral pentagons = icosahedron vertices, unit
ax=[v/np.linalg.norm(v) for v in ico]
opp=[j for j in range(12) if ax[0]@ax[j]<-.99][0]; far=[j for j in range(12) if -.5<ax[0]@ax[j]<-.4]
f1=far[0]; f2=[j for j in far if -.5<ax[f1]@ax[j]<-.4][0]
def aug_dod(k,L):
    P=[tuple(v) for v in dod]
    for i in L:
        d=max(v@ax[i] for v in dod); P.append(tuple(ax[i]*(d+ph_(5))))
    J(k,P)
aug_dod(58,[0]);aug_dod(59,[0,opp]);aug_dod(60,[0,f1]);aug_dod(61,[0,f1,f2])
J(62,[v for i,v in enumerate(ico) if i not in(0,f1)]); P63=[v for i,v in enumerate(ico) if i not in(0,f1,f2)]; J(63,P63)
def tet():
    F=faces_of(P63)
    # the triangle all of whose neighbours are pentagons: its vertices found through coordinates
    P=np.array(P63); h=ConvexHull(P)
    c0=ico[0]+ico[f1]+ico[f2]; 
    for sg in(1,-1):
        d=sg*c0/np.linalg.norm(c0); m=max(P@d); vs=[p for p in P if p@d>m-1e-6]
        if len(vs)==3:
            Q=[tuple(p) for p in P]+[tuple(np.mean(vs,0)+d*ph_(3))]
            try: FF=faces_of(Q)
            except AssertionError: continue
            if sorted(map(len,FF)).count(5)==3 and len(FF)==10: return Q
J(64,tet())
def cap(P,axis,m,k):  # attach the k-gonal cupola on the 2k-gon with given axis; both phases tried
    A=align(P,axis); z=max(p[2] for p in A); B=[p for p in A if p[2]>z-1e-6]; assert len(B)==2*k
    a=np.arctan2(B[0][1],B[0][0]); A=rotz(A,pi/2/k-a)
    x=np.cross(np.array(axis)/np.linalg.norm(axis),[1,.3,.2]); 
    return A,z
def augment(P,axes,k,want):
    # work in original frame: apply align inverse
    res=[]
    for ph in itertools.product((0,1),repeat=len(axes)):
        Q=[tuple(p) for p in P]
        for a_,s in zip(axes,ph):
            a_=np.array(a_)/np.linalg.norm(a_); x=np.cross(a_,[1,.3,.2]); x/=np.linalg.norm(x); y=np.cross(a_,x); M=np.array([x,y,a_])
            A=np.array(P)@M.T; z=max(A[:,2]); B=[p for p in A if p[2]>z-1e-6]; assert len(B)==2*k
            t0=np.arctan2(B[0][1],B[0][0])-pi/2/k
            Q+=[tuple(np.array(p)@M) for p in cupola(k,1,z,t0+s*pi/k)]
        try: F=faces_of(Q)
        except AssertionError: continue
        if want(F): res.append(Q)
    return res[0]
cnt=lambda F:{n:sum(len(f)==n for f in F) for n in set(map(len,F))}
J(66,augment(tc,[(0,0,1)],4,lambda F:cnt(F)=={3:12,4:5,8:5})); J(67,augment(tc,[(0,0,1),(0,0,-1)],4,lambda F:cnt(F)=={3:16,4:10,8:4}))
J(68,augment(td,[ax[0]],5,lambda F:cnt(F)=={3:25,4:5,5:1,10:11}))
J(69,augment(td,[ax[0],ax[opp]],5,lambda F:cnt(F)=={3:30,4:10,5:2,10:10})); J(70,augment(td,[ax[0],ax[f1]],5,lambda F:cnt(F)=={3:30,4:10,5:2,10:10}))
J(71,augment(td,[ax[0],ax[f1],ax[f2]],5,lambda F:cnt(F)=={3:35,4:15,5:3,10:9}))
def gd(k,gy,di):
    P=[]
    m=max(rid@ax[0])
    for v in rid:
        w=v
        dd=[i for i in di if v@ax[i]>m-1e-6]; gg=[i for i in gy if v@ax[i]>m-1e-6]
        if dd: continue
        for i in gg:
            a=ax[i]; K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]); w=w+sin(pi/5)*K@w+(1-cos(pi/5))*K@K@w
        P.append(tuple(w))
    J(k,P)
gd(72,[0],[]);gd(73,[0,opp],[]);gd(74,[0,f1],[]);gd(75,[0,f1,f2],[]);gd(76,[],[0]);gd(77,[opp],[0]);gd(78,[f1],[0]);gd(79,[f1,f2],[0]);gd(80,[],[0,opp]);gd(81,[],[0,f1]);gd(82,[f2],[0,f1]);gd(83,[],[0,f1,f2])
# J91: symmetry D2h, 8+4+2; J92 closed form
def j91():
    f=lambda x: [np.linalg.norm(np.array([.5,.5,x[0]])-[x[1],0,x[2]])-1, 2*x[2]-1 , np.linalg.norm(np.array([.5,.5,x[0]])-[0,x[3],0])-1]
    # squares (+-1/2,+-1/2,+-h); tips (+-a,0,+-1/2); (0,+-b,0); pentagon planar condition checked by faces_of
    for h0 in np.linspace(.3,1.6,14):
        g=lambda x: f(x)+[ np.linalg.det(np.array([[.5,.5,x[0],1],[.5,-.5,x[0],1],[x[1],0,x[2],1],[x[1],0,-x[2],1]]))*0 ]
        for a0 in (.8,1.0,1.3,1.6):
            # pentagon: (1/2,1/2,h),(a,0,1/2),(a,0,-1/2),(1/2,1/2,-h),(0,b,0)
            k=lambda x: f(x)+[np.linalg.norm(np.array([.5,.5,x[0]])-np.array([.5,.5,-x[0]]))-phi]
            s=least_squares(k,[h0,a0,.5,1.],xtol=1e-15,ftol=1e-15,gtol=1e-15)
            if max(map(abs,s.fun))<1e-9:
                h,a,c,b=s.x
                P=[(x,y,z) for x in(.5,-.5) for y in(.5,-.5) for z in(h,-h)]+[(x,0,z) for x in(a,-a) for z in(c,-c)]+[(0,b,0),(0,-b,0)]
                try: F=faces_of(P)
                except Exception: continue
                if cnt(F)=={3:8,4:2,5:4}: return P
J(91,j91())
def j92():
    # squares on the hexagon edges at 90,210,330 deg with top edge B; triangles on the others with apex A; pentagon A B t t' B'
    R=lambda p,k: np.array(rotz([p],2*pi*k/3)[0])
    def pts(v):
        y,z,yA,zA,zt=v; return np.array([.5,y,z]),np.array([0,-yA,zA]),np.array([0,1/sqrt(3),zt])
    def fn(v):
        B,A,t=pts(v); y,z,yA,zA,zt=v
        A1=R(A,1); H=np.array([1.,0,0]); BR=R(np.array([-.5,y,z]),2)
        return [np.linalg.norm(B-np.array([.5,sqrt(3)/2,0]))-1,np.linalg.norm(A1-H)-1,np.linalg.norm(A1-B)-1,np.linalg.norm(B-BR)-phi,np.linalg.norm(t-B)-1]
    for x0 in itertools.product((1.,1.3,1.6),(.4,.7,1.),(1.,1.3,1.6),(.3,.6,.9),(.9,1.2)):
        s=least_squares(fn,x0,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        if max(map(abs,s.fun))>1e-9: continue
        B,A,t=pts(s.x); Q=ng(6)
        for k in range(3): Q+=[tuple(R(B,k)),tuple(R(np.array([-B[0],B[1],B[2]]),k)),tuple(R(A,k)),tuple(R(t,k))]
        try: F=faces_of(Q)
        except Exception: continue
        if cnt(F)=={3:13,4:3,5:3,6:1}: return Q
Q=j92(); assert Q is not None; J(92,Q)
exp={ # expected counts (3,4,5,6,8,10)
'J4':(4,5,0,0,1,0),'J5':(5,5,1,0,0,1),'J6':(10,0,6,0,0,1),'J18':(4,9,0,1,0,0),'J19':(4,13,0,0,1,0),'J20':(5,15,1,0,0,1),'J21':(10,10,6,0,0,1),'J23':(20,5,0,0,1,0),'J24':(25,5,1,0,0,1),'J25':(30,0,6,0,0,1),
'J32':(15,5,7,0,0,0),'J33':(15,5,7,0,0,0),'J34':(20,0,12,0,0,0),'J35':(8,12,0,0,0,0),'J36':(8,12,0,0,0,0),'J37':(8,18,0,0,0,0),'J38':(10,20,2,0,0,0),'J39':(10,20,2,0,0,0),'J40':(15,15,7,0,0,0),'J41':(15,15,7,0,0,0),'J42':(20,10,12,0,0,0),'J43':(20,10,12,0,0,0),
'J44':(20,6,0,0,0,0),'J45':(24,10,0,0,0,0),'J46':(30,10,2,0,0,0),'J47':(35,5,7,0,0,0),'J48':(40,0,12,0,0,0),'J49':(6,2,0,0,0,0),'J50':(10,1,0,0,0,0),'J52':(4,4,2,0,0,0),'J53':(8,3,2,0,0,0),'J55':(8,4,0,2,0,0),'J57':(12,3,0,2,0,0),'J58':(5,0,11,0,0,0),'J59':(10,0,10,0,0,0),'J60':(10,0,10,0,0,0),'J61':(15,0,9,0,0,0),'J62':(10,0,2,0,0,0),'J63':(5,0,3,0,0,0),'J64':(7,0,3,0,0,0),
'J72':(20,30,12,0,0,0),'J73':(20,30,12,0,0,0),'J74':(20,30,12,0,0,0),'J75':(20,30,12,0,0,0),'J76':(15,25,11,0,0,1),'J77':(15,25,11,0,0,1),'J78':(15,25,11,0,0,1),'J79':(15,25,11,0,0,1),'J80':(10,20,10,0,0,2),'J81':(10,20,10,0,0,2),'J82':(10,20,10,0,0,2),'J83':(5,15,9,0,0,3),'J91':(8,2,4,0,0,0),'J92':(13,3,3,1,0,0),
'snub cube':(32,6,0,0,0,0),'snub dodecahedron':(80,0,12,0,0,0),'rhombicuboctahedron':(8,18,0,0,0,0),'rhombicosidodecahedron':(20,30,12,0,0,0),'cuboctahedron':(8,6,0,0,0,0)}
out={}
for k,P in S.items():
    if P is None: print('MISSING',k); continue
    F=faces_of(P); c=cnt(F); out[k]=F
    if k in exp: assert tuple(c.get(n,0) for n in(3,4,5,6,8,10))==exp[k],(k,c)
def mirror(F): return [[[g,(len(F[g])-j)%len(F[g])] for g,j in [f[(-i)%len(f)] for i in range(len(f))]] for f in F]
def fix(F): # check involution
    for a,f in enumerate(F):
        for i,(b,j) in enumerate(f): assert F[b][j]==[a,i]
for k in list(out):
    fix(out[k])
def iso(F,H):
    if len(F)!=len(H): return False
    for b in range(len(H)):
        for r in range(len(H[b])):
            if len(H[b])!=len(F[0]): continue
            M={0:(b,r)}; st=[0]; ok=True
            while st and ok:
                a=st.pop(); hb,rr_=M[a]
                for i,(g,j) in enumerate(F[a]):
                    n=len(F[a]); hg,hj=H[hb][(i+rr_)%n]
                    if len(H[hg])!=len(F[g]): ok=False;break
                    r2=(hj-j)%len(F[g])
                    if g in M:
                        if M[g]!=(hg,r2): ok=False;break
                    else: M[g]=(hg,r2); st.append(g)
            if ok: return True
    return False
chir=[]
for k in list(out):
    m=mirror(out[k]); fix(m)
    if not iso(out[k],m): out[k+' c']=m; chir.append(k)
print('chiral:',chir)
names=[k for k in out if not k.endswith(' c')]
for a,b in itertools.combinations(names,2):
    if sorted(map(len,out[a]))==sorted(map(len,out[b])) and iso(out[a],out[b]): print('ISO!',a,b)
json.dump(out,open('solids/solids_second.json','w')); print(len(out),'solids')
T1="dodecahedron, truncated cube, truncated octahedron, rhombicuboctahedron,truncated cuboctahedron, snub cube, snub cube c, icosidodecahedron,truncated dodecahedron, truncated icosahedron, rhombicosidodecahedron,truncated icosidodecahedron, snub dodecahedron, snub dodecahedron c, j2, j4,j5, j6, j7, j9, j18, j19, j20, j21, j23, j24, j25, j32, j33, j34, j35, j36, j38, j39, j40, j41, j42,j43, j45, j45 c, j46, j46 c, j47, j47 c, j48, j48 c, j49, j52, j53, j55, j57, j58, j59, j60, j61,j63, j64, j66, j67, j68, j69, j70, j71, j72, j73, j74, j75, j76, j77, j78, j79, j80, j81, j82,j83, j91, j92, triangular prism, pentagonal prism, hexagonal prism, octagonal prism,decagonal prism, dodecagonal prism, pentagonal antiprism, octagonal antiprism,decagonal antiprism, dodecagonal antiprism"
T1=[x.strip().replace('j','J') if x.strip()[0]=='j' else x.strip() for x in T1.split(',')]
print(len(T1),'in Table 1; not built:',[x for x in T1 if x not in out])
