# The solids, built purely combinatorially from the standard constructions. Output solids/solids_combinatorial.json
# A solid is a list of faces; every face is the vertex cycle counterclockwise seen from OUTSIDE.
import json, collections, sys
def norm(F):
    ids={}
    return [tuple(ids.setdefault(v,len(ids)) for v in f) for f in F]
def darts(F):
    d={}
    for i,f in enumerate(F):
        for k in range(len(f)):
            e=(f[k],f[(k+1)%len(f)])
            assert e not in d, ('dart twice',e)
            d[e]=(i,k)
    for (a,b) in d: assert (b,a) in d, 'open edge'
    return d
def ring(F):
    # faces/neighbours around each vertex counterclockwise from outside
    nx={}
    for i,f in enumerate(F):
        n=len(f)
        for k in range(n):
            nx.setdefault(f[k],{})[f[(k+1)%n]]=(f[k-1],i)
    R={}
    for v,m in nx.items():
        w=next(iter(m)); r=[];x=w
        while True:
            y,i=m[x]; r.append((x,i)); x=y
            if x==w: break
        assert len(r)==len(m)
        R[v]=r
    return R
def check(F):
    d=darts(F); R=ring(F)
    V=len(R);E=len(d)//2
    assert V-E+len(F)==2
    ang={3:60,4:90,5:108,6:120,8:135,10:144,12:150}
    for v,r in R.items(): assert len(r)>=3 and sum(ang[len(F[i])] for _,i in r)<360
    return True
def prism(n):
    F=[tuple(('t',i) for i in range(n)), tuple(('b',i) for i in reversed(range(n)))]
    for i in range(n):
        j=(i+1)%n; F.append((('b',i),('b',j),('t',j),('t',i)))
    return F
def antiprism(n):
    F=[tuple(('t',i) for i in range(n)), tuple(('b',i) for i in reversed(range(n)))]
    for i in range(n):
        j=(i+1)%n   # b_i below midpoint of t_i t_{i+1}
        F.append((('t',i),('b',i),('t',j))); F.append((('b',i),('b',j),('t',j)))
    return F
def pyramid(n):
    F=[tuple(('b',i) for i in reversed(range(n)))]
    for i in range(n): F.append((('b',i),('b',(i+1)%n),('a',0)))
    return F
def cupola(n):
    m=2*n
    F=[tuple(('b',i) for i in reversed(range(m))), tuple(('t',i) for i in range(n))]
    for i in range(n):
        F.append((('b',2*i),('b',2*i+1),('t',(i+1)%n),('t',i)))
        F.append((('b',(2*i-1)%m),('b',2*i),('t',i)))
    return F
def rotunda():
    m=10
    F=[tuple(('b',i) for i in reversed(range(m))), tuple(('t',i) for i in range(5))]
    for i in range(5):
        F.append((('t',(i+1)%5),('t',i),('m',i)))
        F.append((('b',2*i),('b',2*i+1),('m',i)))
        F.append((('t',i),('m',(i-1)%5),('b',(2*i-1)%m),('b',2*i),('m',i)))
    return F
def glue(A,fa,B,fb,shift):
    # face index fa of A on face fb of B; the vertex k of fa meets the vertex (shift-k) of fb
    a=A[fa]; b=B[fb]; n=len(a); assert len(b)==n
    m={b[(shift-k)%n]:('A',a[k]) for k in range(n)}
    F=[tuple(('A',v) for v in f) for i,f in enumerate(A) if i!=fa]
    F+=[tuple(m.get(v,('B',v)) for v in f) for i,f in enumerate(B) if i!=fb]
    return norm(F)
def other(F,f,k):
    # size of the face across the edge number k of the face f
    d=darts(F); a,b=F[f][k],F[f][(k+1)%len(F[f])]
    return d[(b,a)]
def gluelike(A,fa,B,fb,same):
    """glue so that the pair (size across in A, size across in B) on edge 0 of fa is wanted; same(x,y)->bool must hold on all edges"""
    n=len(A[fa]); res=[]
    for s in range(n):
        ok=True
        for k in range(n):
            # edge k of fa = (a_k,a_{k+1}) meets edge (b_{s-k-1}, b_{s-k}) of fb
            x=len(A[other(A,fa,k)[0]]); y=len(B[other(B,fb,(s-k-1)%n)[0]])
            if not same(x,y): ok=False
        if ok: res.append(s)
    assert res
    return glue(A,fa,B,fb,res[0])
def dual_free_truncate(F):
    R=ring(F); G=[]
    for f in F:
        n=len(f); c=[]
        for k in range(n): a,b=f[k],f[(k+1)%n]; c+=[(a,b),(b,a)]
        G.append(tuple(c))
    for v,r in R.items(): G.append(tuple((v,w) for w,_ in r))
    return norm(G)
def ambo(F):
    R=ring(F); e=lambda a,b:(min(a,b),max(a,b))
    G=[tuple(e(f[k],f[(k+1)%len(f)]) for k in range(len(f))) for f in F]
    G+=[tuple(e(v,w) for w,_ in r) for v,r in R.items()]
    return norm(G)
def expand(F,snub=0):
    R=ring(F); d=darts(F); G=[tuple((v,i) for v in f) for i,f in enumerate(F)]
    G+=[tuple((v,i) for _,i in r) for v,r in R.items()]
    for (a,b),(f,_) in d.items():
        if a<b:
            g=d[(b,a)][0]
            q=[(b,f),(a,f),(a,g),(b,g)]
            if snub==0: G.append(tuple(q))
            elif snub==1: G+= [(q[0],q[1],q[3]),(q[1],q[2],q[3])]   # diagonal (a,f)-(b,g)
            else: G+=[(q[0],q[1],q[2]),(q[0],q[2],q[3])]            # diagonal (b,f)-(a,g)
    return norm(G)
def mirror(F): return [tuple(reversed(f)) for f in F]
def adjfaces(F,i):
    return {other(F,i,k)[0] for k in range(len(F[i]))}
def dist(F,i):
    D={i:0};q=[i]
    for x in q:
        for y in adjfaces(F,x):
            if y not in D: D[y]=D[x]+1;q.append(y)
    return D
def faces(F,n): return [i for i,f in enumerate(F) if len(f)==n]
def bysig(F,vs): # face index by vertex set
    s=set(vs)
    return next(i for i,f in enumerate(F) if set(f)==s)
def multi(F,sel,op):
    """apply op at several faces given as vertex tuples; op keeps the labels of the remaining vertices (we relabel by hand)"""
    raise NotImplementedError
def augment(F,vsets,B,fb,same=None):
    # glue copies of B on the faces with the given vertex tuples, keeping the labels of F
    G=[tuple(('o',v) for v in f) for f in F]; c=0
    for vs in vsets:
        fa=bysig(G,[('o',v) for v in vs]); a=G[fa]; n=len(a); b=B[fb]; good=None
        for s in range(n):
            if same is None or all(same(len(G[other(G,fa,k)[0]]),len(B[other(B,fb,(s-k-1)%n)[0]])) for k in range(n)): good=s;break
        assert good is not None
        c+=1; m={b[(good-k)%n]:a[k] for k in range(n)}
        G=[f for i,f in enumerate(G) if i!=fa]+[tuple(m.get(v,(c,v)) for v in f) for i,f in enumerate(B) if i!=fb]
    return norm(G)
def cupcut(F,penta,gyr):
    """remove the pentagonal cupola round the pentagon given by its vertices; gyr: put it back turned by 36 degrees.  Labels are kept."""
    R=ring(F); ps=set(penta)
    rem=[i for i,f in enumerate(F) if ps&set(f)]
    keep=[f for i,f in enumerate(F) if i not in rem]
    # boundary decagon: darts of removed faces whose reverse is in a kept face
    d=darts(F); nx={}
    for (a,b),(i,_) in d.items():
        if i not in rem and d[(b,a)][0] in rem: nx[b]=a   # new face must hold b->a ... reversed below
    st=next(iter(nx)); c=[st]; x=nx[st]
    while x!=st: c.append(x); x=nx[x]
    assert len(c)==10
    keep.append(tuple(c))
    darts(keep)
    if not gyr: return keep
    # old kinds across the decagon: glue so that every edge meets the other kind
    fa=len(keep)-1; C=cupola(5)
    oldk=[len(F[d[(c[k],c[(k+1)%10])][0]]) for k in range(10)]
    for s in range(10):
        new=[len(C[other(C,0,(s-k-1)%10)[0]]) for k in range(10)]
        if all(x!=y for x,y in zip(oldk,new)): break
    else: raise Exception
    b=C[0]; t=('g',)+tuple(sorted(map(str,ps)))
    m={b[(s-k)%10]:c[k] for k in range(10)}
    return keep[:-1]+[tuple(m.get(v,(t,v)) for v in f) for i,f in enumerate(C) if i!=0]
S={}
tet=norm(pyramid(3)); cube=norm(prism(4)); oct_=norm(antiprism(3))
ico=norm(glue(glue(antiprism(5),0,pyramid(5),0,0),0,pyramid(5),0,0))
def dual(F):
    R=ring(F); return norm([tuple(i for _,i in r) for v,r in R.items()])
dode=dual(ico)
S.update({'tetrahedron':tet,'cube':cube,'octahedron':oct_,'icosahedron':ico,'dodecahedron':dode})
S['truncated_tetrahedron']=dual_free_truncate(tet); S['cuboctahedron']=ambo(cube); S['truncated_cube']=dual_free_truncate(cube)
S['truncated_octahedron']=dual_free_truncate(oct_); S['rhombicuboctahedron']=expand(cube); S['truncated_cuboctahedron']=dual_free_truncate(ambo(cube))
S['snub_cube_L']=expand(cube,1); S['snub_cube_R']=expand(cube,2)
S['icosidodecahedron']=ambo(dode); S['truncated_dodecahedron']=dual_free_truncate(dode); S['truncated_icosahedron']=dual_free_truncate(ico)
rid=expand(dode); S['rhombicosidodecahedron']=rid; S['truncated_icosidodecahedron']=dual_free_truncate(ambo(dode))
S['snub_dodecahedron_L']=expand(dode,1); S['snub_dodecahedron_R']=expand(dode,2)
nm={3:'triangular',5:'pentagonal',6:'hexagonal',8:'octagonal',10:'decagonal',12:'dodecagonal',4:'square'}
for n in (3,5,6,8,10,12): S[nm[n]+'_prism']=norm(prism(n))
for n in (4,5,6,8,10,12): S[nm[n]+'_antiprism']=norm(antiprism(n))
P=pyramid;C=cupola;Ro=rotunda()
S['j1']=norm(P(4));S['j2']=norm(P(5));S['j3']=norm(C(3));S['j4']=norm(C(4));S['j5']=norm(C(5));S['j6']=norm(Ro)
for j,n in ((7,3),(8,4),(9,5)): S['j%d'%j]=glue(prism(n),0,P(n),0,0)
for j,n in ((10,4),(11,5)): S['j%d'%j]=glue(antiprism(n),0,P(n),0,0)
for j,n in ((12,3),(13,5)): S['j%d'%j]=glue(P(n),0,P(n),0,0)
for j,n in ((14,3),(15,4),(16,5)): x=S['j%d'%(j-7)]; S['j%d'%j]=glue(x,0,P(n),0,0)
S['j17']=glue(S['j10'],0,P(4),0,0)
for j,B in ((18,C(3)),(19,C(4)),(20,C(5)),(21,Ro)): S['j%d'%j]=glue(prism(len(B[0])),0,B,0,0)
for j,B in ((22,C(3)),(23,C(4)),(24,C(5)),(25,Ro)): S['j%d'%j]=glue(antiprism(len(B[0])),0,B,0,0)
eq=lambda x,y:x==y; ne=lambda x,y:x!=y
S['j27']=gluelike(C(3),0,C(3),0,eq);S['j28']=gluelike(C(4),0,C(4),0,eq);S['j29']=gluelike(C(4),0,C(4),0,ne)
S['j30']=gluelike(C(5),0,C(5),0,eq);S['j31']=gluelike(C(5),0,C(5),0,ne)
# cupola-rotunda: ortho = end pentagons aligned = square of the cupola over triangle of the rotunda
al=lambda x,y:(x,y) in ((4,3),(3,5)); un=lambda x,y:(x,y) in ((4,5),(3,3))
S['j32']=gluelike(C(5),0,Ro,0,al);S['j33']=gluelike(C(5),0,Ro,0,un);S['j34']=gluelike(Ro,0,Ro,0,eq)
# elongated: glue the second cap on the far prism face; edge k of the top is over the square k; follow it by trying all turns and testing the pairing across the prism
def elong(A,B,pair):
    n=len(A[0]); X=glue(prism(n),0,A,0,0); big=faces(X,n) ; f0=[i for i in range(len(X)) if len(X[i])==n and all(len(X[other(X,i,k)[0]])==4 for k in range(n))]
    fb=next(i for i in f0 if i==0) # the bottom of the prism is the first remaining face
    b=X[fb]
    for s in range(n):
        ok=True
        for k in range(n):
            sq,e=other(X,fb,k); top=other(X,sq,(e+2)%4)
            x=len(X[top[0]]); y=len(B[other(B,0,(s-k-1)%n)[0]])
            if not pair(x,y): ok=False;break
        if ok: return glue(X,fb,B,0,s)
    raise Exception
S['j35']=elong(C(3),C(3),eq);S['j36']=elong(C(3),C(3),ne);S['j37']=elong(C(4),C(4),ne)
S['j38']=elong(C(5),C(5),eq);S['j39']=elong(C(5),C(5),ne);S['j40']=elong(C(5),Ro,al);S['j41']=elong(C(5),Ro,un)
S['j42']=elong(Ro,Ro,eq);S['j43']=elong(Ro,Ro,ne)
def gyro(A,B,s):
    n=len(A[0]); X=glue(antiprism(n),0,A,0,0); return glue(X,0,B,0,s)
for j,(A,B) in {44:(C(3),C(3)),45:(C(4),C(4)),46:(C(5),C(5)),47:(C(5),Ro),48:(Ro,Ro)}.items():
    S['j%d_L'%j]=gyro(A,B,0);S['j%d_R'%j]=gyro(A,B,1)
def aug(F,sel,B,same=None): return augment(F,[F[i] for i in sel],B,0,same)
def sides(n): return [i for i in range(2,n+2)]
p3,p5,p6=(norm(prism(n)) for n in (3,5,6))
S['j49']=aug(p3,[2],P(4));S['j50']=aug(p3,[2,3],P(4));S['j51']=aug(p3,[2,3,4],P(4))
S['j52']=aug(p5,[2],P(4));S['j53']=aug(p5,[2,4],P(4))
S['j54']=aug(p6,[2],P(4));S['j55']=aug(p6,[2,5],P(4));S['j56']=aug(p6,[2,4],P(4));S['j57']=aug(p6,[2,4,6],P(4))
def triple(F,n):
    fs=faces(F,n)
    if n!=5 or True:
        # graph of the 12 big faces of an icosahedrally symmetric solid: opposite / near / far by dodecahedral distance
        pass
    return fs
def selection(F,n):
    """12 faces of size n: returns (a, opposite of a, meta partner b, third c with a,b,c mutually meta)"""
    fs=faces(F,n); assert len(fs)==12
    # distance between n-faces in the face graph; nearest 5 = neighbours, farthest = opposite
    D={i:dist(F,i) for i in fs}; a=fs[0]
    ds=sorted((D[a][j],j) for j in fs if j!=a)
    vals=[x for x,_ in ds]
    assert vals[4]<vals[5] and vals[9]<vals[10] , vals
    near={i:{j for j in fs if j!=i and D[i][j]==vals[0]} for i in fs}
    opp={i:next(j for j in fs if D[i][j]==vals[10]) for i in fs}
    meta={i:[j for j in fs if j!=i and j not in near[i] and j!=opp[i]] for i in fs}
    b=meta[a][0]; c=next(j for j in meta[a] if j in meta[b])
    return a,opp[a],b,c
a,o,b,c=selection(dode,5)
S['j58']=aug(dode,[a],P(5));S['j59']=aug(dode,[a,o],P(5));S['j60']=aug(dode,[a,b],P(5));S['j61']=aug(dode,[a,b,c],P(5))
# icosahedron vertices: diminish
def dimin(F,v):
    r=ring(F)[v]; return [f for f in F if v not in f]+[tuple(w for w,_ in r)]
nb=lambda F,v:{w for w,_ in ring(F)[v]}
v0=0; N0=nb(ico,0); far=[v for v in range(12) if v!=0 and v not in N0]; opv=next(v for v in far if not (nb(ico,v)&N0)); me=[v for v in far if v!=opv]
v1=me[0]; v2=next(v for v in me if v!=v1 and v not in nb(ico,v1) and (nb(ico,v)&nb(ico,v1)))
S['j62']=norm(dimin(dimin(ico,v0),v1)); j63=norm(dimin(dimin(dimin(ico,v0),v1),v2)); S['j63']=j63
t=next(i for i in faces(j63,3) if all(len(j63[x])==5 for x in adjfaces(j63,i)))
S['j64']=aug(j63,[t],P(3))
sqt=lambda x,y:(x==3)==(y==4)   # small triangle of the truncated solid meets a square of the cupola
S['j65']=aug(S['truncated_tetrahedron'],[faces(S['truncated_tetrahedron'],6)[0]],C(3),sqt)
tc=S['truncated_cube']; o8=faces(tc,8); a8=o8[0]; opp8=next(i for i in o8 if i!=a8 and i not in adjfaces(tc,a8))
S['j66']=aug(tc,[a8],C(4),sqt);S['j67']=aug(tc,[a8,opp8],C(4),sqt)
td=S['truncated_dodecahedron']
# decagon graph distances in td: adjacency is direct
fs=faces(td,10); near={i:{j for j in adjfaces(td,i) if len(td[j])==10} for i in fs}; a=fs[0]
o=next(j for j in fs if j!=a and j not in near[a] and not near[j]&near[a]); ma=[j for j in fs if j!=a and j!=o and j not in near[a]]
b=ma[0]; c=next(j for j in ma if j!=b and j not in near[b] and near[j]&near[b])
S['j68']=aug(td,[a],C(5),sqt);S['j69']=aug(td,[a,o],C(5),sqt);S['j70']=aug(td,[a,b],C(5),sqt);S['j71']=aug(td,[a,b,c],C(5),sqt)
fs=faces(rid,5); near={i:{j for x in adjfaces(rid,i) for j in adjfaces(rid,x) if len(rid[j])==5 and j!=i} for i in fs}
a=fs[0]; assert all(len(x)==5 for x in near.values())
o=next(j for j in fs if j!=a and j not in near[a] and not near[j]&near[a]); ma=[j for j in fs if j!=a and j!=o and j not in near[a]]
b=ma[0]; c=next(j for j in ma if j!=b and j not in near[b] and near[j]&near[b])
def rd(ops):
    F=rid
    for i,g in ops: F=cupcut(F,rid[i],g)
    return norm(F)
S['j72']=rd([(a,1)]);S['j73']=rd([(a,1),(o,1)]);S['j74']=rd([(a,1),(b,1)]);S['j75']=rd([(a,1),(b,1),(c,1)])
S['j76']=rd([(a,0)]);S['j77']=rd([(o,1),(a,0)]);S['j78']=rd([(b,1),(a,0)]);S['j79']=rd([(b,1),(c,1),(a,0)])
S['j80']=rd([(a,0),(o,0)]);S['j81']=rd([(a,0),(b,0)]);S['j82']=rd([(c,1),(a,0),(b,0)]);S['j83']=rd([(a,0),(b,0),(c,0)])
# J91, coordinates (phi/2,1/2,1/2), (1/2,0,phi^2/2), (0,phi/2,0) with all signs; vertex names by signs
def j91():
    q=lambda x,y,z:('q',x,y,z); e=lambda x,z:('e',x,z); w=lambda y:('w',y); F=[]
    ph=(1+5**.5)/2
    pos=lambda v: (v[1]*ph/2,v[2]/2,v[3]/2) if v[0]=='q' else ((v[1]/2,0,v[2]*ph*ph/2) if v[0]=='e' else (0,v[1]*ph/2,0))
    for x in (1,-1):
        F.append([q(x,1,1),q(x,-1,1),q(x,-1,-1),q(x,1,-1)])
        for z in (1,-1): F.append([q(x,1,z),q(x,-1,z),e(x,z)])
        for y in (1,-1): F.append([q(x,y,1),q(x,y,-1),w(y)])
    for y in (1,-1):
        for z in (1,-1): F.append([w(y),q(1,y,z),e(1,z),e(-1,z),q(-1,y,z)])
    G=[]
    for f in F:
        p=[pos(v) for v in f]; n=len(f)
        for i in range(n):
            assert abs(sum((s-t)**2 for s,t in zip(p[i],p[(i+1)%n]))-1)<1e-12
        u=[p[1][i]-p[0][i] for i in range(3)];v=[p[2][i]-p[1][i] for i in range(3)]
        cr=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
        G.append(tuple(f) if sum(s*t for s,t in zip(cr,p[0]))>0 else tuple(reversed(f)))
    return norm(G)
S['j91']=j91()
def j92():
    A=lambda i:('A',i%3); L=lambda i:('L',i%3); Q=lambda i:('R',i%3); C_=lambda i:('C',i%3); H=lambda i:('H',i%6)
    # going round counterclockwise from above: L_i, R_i under A_i; C_i between R_i and L_{i+1}; H_{2i},H_{2i+1} under L_i,R_i
    F=[(A(0),A(1),A(2)),tuple(H(i) for i in reversed(range(6)))]
    for i in range(3):
        F.append((A(i),L(i),Q(i))); F.append((A(i),Q(i),C_(i),L(i+1),A(i+1)))
        F.append((L(i),H(2*i),H(2*i+1),Q(i)))
        F.append((Q(i),H(2*i+1),C_(i))); F.append((C_(i),H(2*i+1),H(2*i+2))); F.append((C_(i),H(2*i+2),L(i+1)))
    return norm(F)
S['j92']=j92()
def iso(F,G):
    """orientation preserving isomorphism by dart propagation"""
    if sorted(map(len,F))!=sorted(map(len,G)): return False
    dF,dG=darts(F),darts(G)
    def canon(F,d,start):
        code=[];num={start:0};q=[start]
        for e in q:
            i,k=d[e]; n=len(F[i]); nx=(F[i][(k+1)%n],F[i][(k+2)%n]); rv=(e[1],e[0])
            for y in (nx,rv):
                if y not in num: num[y]=len(num);q.append(y)
            code.append((n,num[nx],num[rv]))
        return code
    s=canon(F,dF,next(iter(dF)))
    return any(canon(G,dG,e)==s for e in dG)
if __name__=='__main__':
    for n,F in S.items():
        S[n]=F=norm(F); check(F)
    out={}
    for n,F in S.items():
        cnt=dict(sorted(collections.Counter(map(len,F)).items())); R=ring(F)
        ch=iso(F,mirror(F))
        vc=collections.Counter()
        for v,r in R.items():
            c=[len(F[i]) for _,i in r]; vc['.'.join(map(str,min(min(c[k:]+c[:k],(c[k:]+c[:k])[::-1]) for k in range(len(c)))))]+=1
        print(n,'V',len(R),'F',len(F),cnt,'achiral' if ch else 'CHIRAL',dict(vc))
        out[n]=[list(f) for f in F]
    for a in ('snub_cube','snub_dodecahedron','j44','j45','j46','j47','j48'):
        assert iso(S[a+'_L'],mirror(S[a+'_R'])) and not iso(S[a+'_L'],S[a+'_R']), a
    names=list(S)
    for i,a in enumerate(names):
        for b in names[:i]: assert not iso(S[a],S[b]),(a,b)
    json.dump(out,open('solids/solids_combinatorial.json','w'))
    print(len(out),'solids, pairwise not isomorphic')
