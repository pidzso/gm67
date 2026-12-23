"""Section 9.1, second program: J57 from its list of faces (solids/solids_combinatorial.json), without coordinates. The colours and the shapes to which
the sides lead are read off the solid, Lemma 9.1 is checked with colourings of the tiles at a vertex, and Lemma 9.3 on all placements with
positions modulo 3: the label is constant under all rolls but those between a triangle and a hexagon, where both parts change.
Colours: A black, B white, C grey. Controls: the rule on shapes dropped; the rolls between triangles and hexagons allowed."""
import json
from itertools import product
from collections import Counter
FACES=json.load(open('solids/solids_combinatorial.json'))['j57']
side={(f[i],f[(i+1)%len(f)]):k for k,f in enumerate(FACES) for i in range(len(f))}
N=[[side[f[(i+1)%len(f)],f[i]] for i in range(len(f))] for f in FACES]; n=[len(l) for l in N]
print('faces',sorted(n))
# dart (f,i): side i of face f. at the end of side i the next side is i+1; two faces may share only one edge
back={(f,i):(g,N[g].index(f)) for f,l in enumerate(N) for i,g in enumerate(l)}; assert all(l.count(g)==1 for l in N for g in l)
# vertex at the end of dart d: d -> partner of side i+1 -> ...
nxt=lambda d:(d[0],(d[1]+1)%n[d[0]])
end={}; cyc=[]
for d in back:
    if d in end: continue
    o=[]; e=d
    while e not in end: end[e]=len(cyc); o.append(e); e=back[nxt(e)]
    assert e==d; cyc.append(o)
print('vertices',len(cyc),'Euler',len(cyc)-len(back)//2+len(N))
start=lambda d:end[(d[0],(d[1]-1)%n[d[0]])]
assert all(start(d)==end[back[d]] and end[d]==start(back[d]) for d in back)
apex=[v for v,o in enumerate(cyc) if all(n[f]==3 for f,_ in o)]; print('vertices with triangles only',len(apex))
col={v:'C' for v in apex}; s=[v for v in range(len(cyc)) if v not in col][0]; col[s]='B'; st=[s]
while st:
    v=st.pop()
    for d in back:
        if start(d)==v and end[d] not in apex:
            w='B' if col[v]=='A' else 'A'
            if end[d] not in col: col[end[d]]=w; st.append(end[d])
            assert col[end[d]]==w
assert len(col)==15
R={}
for d in back:
    x=(col[start(d)],col[end[d]],n[d[0]]); R.setdefault(x,set()).add(n[back[d][0]])
print('seen from outside:')
for x in sorted(R): assert len(R[x])==1; print('side',x[0]+x[1],'of a',x[2],'-gon leads to',*R[x])
# rotations: dart maps
D=list(back); aut=0; orb=set()
for t in D:
    m={D[0]:t}; q=[D[0]]; ok=n[D[0][0]]==n[t[0]]
    while q and ok:
        a=q.pop()
        for f in (nxt,back.get):
            u,w=f(a),f(m[a])
            if n[u[0]]!=n[w[0]] or m.get(u,w)!=w: ok=False; break
            if u not in m: m[u]=w; q.append(u)
    if ok: aut+=1; orb.add(tuple(sorted(m.items()))); assert all(col[start(a)]==col[start(m[a])] for a in m)
print('rotations',aut,'all keep the colours; darts per shape / rotations',{k:sum(n[d[0]]==k for d in D)//aut for k in (3,4,6)})
# from above the face on the ground is run the other way round: side xy of the tile is the side yx of the face
NEXT={(m,y+x):next(iter(v)) for (x,y,m),v in R.items()}
assert NEXT[3,'AB']==6 and NEXT[6,'AB']==4 and NEXT[4,'AB']==3   # A is black in (R2)
def mulz(v): a,b,c,d=v; return (-d,a,b+d,c)
Z=[(1,0,0,0)]
for _ in range(11): Z.append(mulz(Z[-1]))
add=lambda u,v: tuple(x+y for x,y in zip(u,v))
STEP={3:4,4:3,6:2}
COL={3:['ABC','BCA','CAB','ACB','CBA','BAC'],4:['ABAB','BABA'],6:['ABABAB','BABABA']}
# F9 = F3[i], elements (a,b)=a+bi ; z -> -i
def F(v): # 1, z=-i, z^2=-1, z^3=i
    return ((v[0]-v[2])%3,(-v[1]+v[3])%3)
fa=lambda x,y:((x[0]+y[0])%3,(x[1]+y[1])%3); fm=lambda k,x:(k*x[0]%3,k*x[1]%3)
def label(n,p,k,col):
    P=[];q=p;d=k
    for i in range(n): P.append(q); q=add(q,Z[d%12]); d+=STEP[n]
    dirs=[(k+i*STEP[n])%12 for i in range(n)]
    if n==4:
        s=fm(-1,fa(F(P[0]),F(P[2])))
        par=[dirs[i]%2 for i in range(4) if NEXT[4,col[i]+col[(i+1)%4]]==6]; assert par[0]==par[1]
        return s,par[0]
    if n==6:
        h=F(add(P[0],Z[(k+2)%12])); eps={F(Z[(dirs[i]-3)%12]) for i in range(6) if NEXT[6,col[i]+col[(i+1)%6]]==4}; assert len(eps)==1
        return fa(h,fm(-1,eps.pop())),dirs[0]%2
    j=col.index('C'); b=(j+1)%3; e=col[b]+col[(b+1)%3]; beta=F(Z[(dirs[b]-3)%12]); de=beta if NEXT[3,e]==4 else fm(-1,beta)
    return fa(F(P[j]),fm(-1,de)),1-dirs[0]%2
def vert(shapes=True):   # number of choices of states that contradict Lemma 9.1
    exc=0
    for t in [(3,)*6,(3,3,3,3,6),(3,3,3,4,4),(3,3,4,3,4),(3,4,6,4),(3,4,4,6),(3,3,6,6),(3,6,3,6),(4,)*4,(6,)*3]:
        m=len(t)
        # each tile state at v: colours (v, next vertex on the clockwise edge, next on the counterclockwise edge)
        opt=[[(a,b,x) for a,b,x in product('ABC',repeat=3) if (n==3 and len({a,b,x})==3) or (n!=3 and b==x!=a and 'C' not in (a,b))] for n in t]
        cnt={}
        for s in product(*opt):
            u=0
            for i in range(m):
                L=(i+1)%m; # edge between tile i (clockwise side, on the right) and tile L (left)
                a,_,x=s[i]; a2,b2,_=s[L]
                if a!=a2 or x!=b2: u+=1; continue
                # the edge from v to x has tile L on its left and tile i on its right
                u+=shapes and not (NEXT.get((t[L],a+x))==t[i] and NEXT.get((t[i],x+a))==t[L])
            cnt[u]=cnt.get(u,0)+1
            exc+=u<2 and not (u==0 and t==(3,)*6 and all(x[0]=='C' for x in s))
        if shapes: print(t,'uncrossed edges : number of choices of states',dict(sorted(cnt.items())))
    return exc
print('exceptions to Lemma 9.1',vert(),'; control (rule on shapes dropped)',vert(False))
# Lemma 9.3: placements (shape, first vertex modulo 3, direction, colouring); the label depends on the position modulo sqrt 3 only
M=3; mod=lambda p:tuple(x%M for x in p); V=list(product(range(M),repeat=4))
def orbits(TH):
    par={}
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    X=[(m,p,k,col) for m in (3,4,6) for p in V for k in range(12) for col in COL[m]]
    for x in X: par[x]=x
    rolls=same=th=both=0
    for x in X:
        m,p,k,col=x; q=p; d=k; l=label(*x)
        for j in range(m):
            e=col[j]+col[(j+1)%m]; q2=mod(add(q,Z[d%12])); m2=NEXT[m,e]
            y=(m2,q2,(d+6)%12,next(z for z in COL[m2] if z[:2]==e[::-1])); l2=label(*y)
            if {m,m2}=={3,6}: th+=1; both+=l[0]!=l2[0] and l[1]!=l2[1]
            else: rolls+=1; same+=l==l2
            if TH or {m,m2}!={3,6}: par[find(x)]=find(y)
            # the same placement with the next side as the first one
            q=q2; d+=STEP[m]
            par[find(x)]=find((m,q,d%12,col[j+1:]+col[:j+1]))
    L={}
    for x in X: L.setdefault(find(x),set()).add(label(*x))
    return len(X),rolls,same,th,both,L
X,rolls,same,th,both,L=orbits(False)
print('placements',X,'; rolls not between triangle and hexagon',rolls,', label unchanged',same,'; rolls between triangle and hexagon',th,', both parts changed',both)
print('orbits without the rolls between triangle and hexagon',len(L),', labels in each',sorted(set(map(len,L.values()))),', different labels',len(set().union(*L.values())))
L=orbits(True)[-1]
print('control, all rolls: orbits',len(L),', labels in it',*map(len,L.values()))
