# Builds J20, J40, J41 and controls from coordinates (convex hull, coplanar facets merged), checks unit edges, writes the neighbours
# over the edges to solids/solids_paths.json
import json, itertools, math, numpy as np
from scipy.spatial import ConvexHull
def ring(n,ph,z,R=None):
    R=R or 0.5/math.sin(math.pi/n)
    return [np.array([R*math.cos(ph+2*math.pi*k/n),R*math.sin(ph+2*math.pi*k/n),z]) for k in range(n)]
def cup(n,ph,z,s):   # base 2n-gon at height z (edges centred at angle 0 + k*pi/n), top n-gon, edge centred at angle ph
    r=0.5/math.sin(math.pi/n); R=0.5/math.sin(math.pi/2/n)
    h=math.sqrt(1-(R*math.cos(math.pi/2/n)-r*math.cos(math.pi/n))**2)
    return ring(2*n,math.pi/2/n,z), ring(n,ph+math.pi/n,z+s*h)
def rot(ph,z,s):     # pentagonal rotunda, base decagon at height z, pentagon edge centred at angle ph
    f=(1+5**.5)/2; V=[]
    for a in (f,-f):
        for i in range(3):
            v=[0,0,0]; v[i]=a; V.append(v)
    for sg in itertools.product((1,-1),repeat=3):
        b=[sg[0]/2,sg[1]*f/2,sg[2]*f*f/2]
        for i in range(3): V.append(b[i:]+b[:i])
    V=np.array(V,float); ax=np.array([0,1,f]) ; best=None
    for ax in (np.array([0,1,f]),np.array([0,f,1])):
        ax=ax/np.linalg.norm(ax); d=V@ax
        if (abs(d)<1e-9).sum()==10: best=ax
    ax=best; e1=np.cross(ax,[1,0,0]); e1/=np.linalg.norm(e1); e2=np.cross(ax,e1)
    P=[np.array([v@e1,v@e2,v@ax]) for v in V if v@ax>-1e-9]
    zm=max(p[2] for p in P); top=sorted(math.atan2(p[1],p[0]) for p in P if p[2]>zm-1e-6)
    a=ph+math.pi/5-top[0]; c,sn=math.cos(a),math.sin(a)
    return [np.array([c*p[0]-sn*p[1],sn*p[0]+c*p[1],z+s*p[2]]) for p in P]
S={}
def cupv(n,ph,z,s): a,b=cup(n,ph,z,s); return a+b
p5=2*math.pi/10
# cupola on top: pentagon edge (hence square) at angle 0
S['j20']=cupv(5,0,1,1)+ring(10,math.pi/10,0)
S['j39']=cupv(5,0,1,1)+cupv(5,p5,0,-1)
S['j40']=cupv(5,0,1,1)+rot(0,0,-1)
S['j41']=cupv(5,0,1,1)+rot(p5,0,-1)
S['j36']=cupv(3,0,1,1)+cupv(3,math.pi/3,0,-1)
S['j35']=cupv(3,0,1,1)+cupv(3,0,0,-1)
def faces(P):
    Q=[]
    for p in P:
        if all(np.linalg.norm(p-q)>1e-6 for q in Q): Q.append(p)
    P=np.array(Q); H=ConvexHull(P); eq=[]
    for e in H.equations:
        if all(np.linalg.norm(e-f)>1e-6 for f in eq): eq.append(e)
    F=[]
    for e in eq:
        I=[i for i in range(len(P)) if abs(P[i]@e[:3]+e[3])<1e-7]; c=P[I].mean(0); n=e[:3]
        u=P[I[0]]-c; u/=np.linalg.norm(u); v=np.cross(n,u)
        I.sort(key=lambda i:math.atan2((P[i]-c)@v,(P[i]-c)@u)); k=len(I)
        for a in range(k): assert abs(np.linalg.norm(P[I[a]]-P[I[a-1]])-1)<1e-7
        r=[np.linalg.norm(P[i]-c) for i in I]; assert max(r)-min(r)<1e-7
        F.append(I)
    return F
def adj(F):
    E={(f[k],f[(k+1)%len(f)]):(i,k) for i,f in enumerate(F) for k in range(len(f))}
    return [[E[f[(k+1)%len(f)],f[k]] for k in range(len(f))] for f in F]
if __name__=='__main__':
    from collections import Counter
    out={}
    for k,P in S.items():
        A=adj(faces(P)); out[k]=A
        print(k,'faces by size',dict(sorted(Counter(map(len,A)).items())),'neighbours of the squares',dict(Counter(tuple(sorted(len(A[g]) for g,_ in f)) for f in A if len(f)==4)))
    json.dump(out,open('solids/solids_paths.json','w'))
