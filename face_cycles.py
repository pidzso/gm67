# Face cycles used in Sections 4, 5 and 7 (sizes of the neighbours of each face of size 3, 4, 6 in cyclic order, with multiplicity), the hands
# of J45 to J48, the solids on 3^6 and 4^4, and J35 on the snub square tiling (every tile class met, but only 7/9 of the tiles).
from rollers_lib import *
SS=prod(1,1); print('prod(1,1)',SS.types,len(SS.sizes))
J35=elong(3,'c',0);J36=elong(3,'c',1);J18=elong(3,None,0)
for n,P in (('J35',J35),('J36',J36),('J18',J18),('cubocta',cubocta())): print(n,'on snub square',report(P,SS))
# cycles
def cyc(P):
    S,N=P; c=Counter()
    for f,n in enumerate(S):
        r=[S[N[f][i][0]] for i in range(n)]; al=[tuple(r[i:]+r[:i]) for i in range(n)]; r.reverse(); al+=[tuple(r[i:]+r[:i]) for i in range(n)]
        if n in(3,4,6): c[(n,min(al))]+=1
    return dict(c)
def delete(P,V,idx): return [v for i,v in enumerate(V) if i not in idx]
ph=(1+5**.5)/2
def evenperm(v): a,b,c=v; return [(a,b,c),(b,c,a),(c,a,b)]
RID=set()
for s in itertools.product((1,-1),repeat=3):
    for b in ((1,1,ph**3),(ph*ph,ph,2*ph),(2+ph,0,ph*ph)):
        for p in evenperm(tuple(x*y for x,y in zip(s,b))): RID.add(tuple(round(x,10)+0. for x in p))
RID=np.array(sorted(RID)); assert len(RID)==60
ax=[]
for s in itertools.product((1,-1),repeat=2):
    for p in evenperm((0,s[0]*1,s[1]*ph)): ax.append(np.array(p)/np.linalg.norm(p))
A=[]
for a in ax:
    h=RID@a; A.append(np.where(h>h.max()-1e-6)[0])
A0=A if all(len(x)==5 for x in A) else None
if A0 is None:
    ax=[a[[1,0,2]] for a in ax]; A=[np.where(RID@a>(RID@a).max()-1e-6)[0] for a in ax]
assert all(len(x)==5 for x in A),[len(x) for x in A]
def op(i): return min(range(12),key=lambda j: ax[i]@ax[j])
def nonadj(i): return [j for j in range(12) if j!=i and -0.9<ax[i]@ax[j]<0]
def mod(gy,dim):
    V=RID.copy()
    for g in gy:
        a=ax[g]; c,s=math.cos(math.pi/5),math.sin(math.pi/5)
        for i in A[g]: v=RID[i]; V[i]=c*v+s*np.cross(a,v)+(1-c)*(a@v)*a
    dele={i for d in dim for i in A[d]}
    return faces([V[i] for i in range(60) if i not in dele])
o=op(0); m=nonadj(0)[0]; m2=[j for j in nonadj(0) if j in nonadj(m)][0]
W={'J72':mod([0],[]),'J73':mod([0,o],[]),'J74':mod([0,m],[]),'J75':mod([0,m,m2],[]),'J76':mod([],[0]),'J77':mod([o],[0]),'J78':mod([m],[0]),'J79':mod([m,m2],[0]),'J80':mod([],[0,o]),'J81':mod([],[0,m]),'J82':mod([m2],[0,m]),'J83':mod([],[0,m,m2]),'RID':mod([],[])}
W.update(J4=faces(poly(8,0,0)+cupcap(4,0,1,0)),J5=faces(poly(10,0,0)+cupcap(5,0,1,0)),
 J32=faces(poly(10,0,0)+cupcap(5,0,1,0)+rotcap(0,-1,1)),J33=faces(poly(10,0,0)+cupcap(5,0,1,0)+rotcap(0,-1,0)),
 J19=elong(4,None,0),J20=elong(5,None,0),J21=elong(5,None,0,'r'),J38=elong(5,'c',0),J39=elong(5,'c',1),J40=elong(5,'r',1),J41=elong(5,'r',0),
 J42=elong(5,'r',0,'r'),J43=elong(5,'r',1,'r'),J23=gyro(4,'c',None,0),J24=gyro(5,'c',None,0),J47=gyro(5,'c','r',0),J47c=gyro(5,'c','r',1),
 J48=gyro(5,'r','r',0),prism=prism(3),J52=augprism(5,[0]),J53=augprism(5,[0,2]),J57=augprism(6,[0,2,4]),rco=rco(),
 J7=faces(poly(3,.5,0)+poly(3,-.5,0)+[(0,0,.5+math.sqrt(2/3))]),J9=faces(poly(5,.5,0)+poly(5,-.5,0)+[(0,0,.5+math.sqrt(1-.25/math.sin(math.pi/5)**2))]))
for k in sorted(W): print(k,dict(sorted(Counter(W[k][0]).items())),cyc(W[k]))
# chirality of the two hands of J45..J48: isomorphic to each other's mirror, not to itself
def iso(P,Q):
    S,N=P;R,M=Q
    if sorted(S)!=sorted(R): return False
    f0=min(range(len(S)),key=lambda f:Counter(S)[S[f]])
    for g0 in range(len(R)):
        if R[g0]!=S[f0]: continue
        for r in range(S[f0]):
            mp={f0:(g0,r)}; q=[f0]; ok=True
            while q and ok:
                f=q.pop(); g,s=mp[f]; n=S[f]
                for i in range(n):
                    f2,i2=N[f][i]; g2,j2=M[g][(i+s)%n]
                    if S[f2]!=R[g2]: ok=False;break
                    w=(g2,(j2-i2)%S[f2])
                    if f2 in mp:
                        if mp[f2]!=w: ok=False;break
                    else: mp[f2]=w; q.append(f2)
            if ok: return True
    return False
for nm,a in (('J45',(4,'c','c')),('J46',(5,'c','c')),('J47',(5,'c','r')),('J48',(5,'r','r'))):
    x,y=gyro(*a,0),gyro(*a,1); print(nm,'hand0~mirror(hand1)',iso(x,mirror(y)),' hand0~hand1',iso(x,y))
s=snub(); print('snub ~ mirror',iso(s,mirror(s)))
# uniform tilings
z=(0,)*4
T36=Tiling([(3,z,0),(3,z,2)],U[0],U[2]); T44=Tiling([(4,z,0)],U[0],U[3])
for k in sorted(W):
    r=[report(W[k],T36),report(W[k],T44)]; bad=any(x and x[0][0]==1 for x in r)
    if bad: print('ROLLS on 3^6/4^4:',k,r)
print('cube on 4^4',report(prism(4),T44)[0]); print('done uniform')
