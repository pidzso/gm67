# Used by uniform_second.py: exact check of periodic tilings (ring Z[zeta_24]) and exact periodic roller with Z^2 offsets
import json,sys
S=json.load(open('solids/solids_second.json'))
D=8
def red(p): # polynomial in z, z^8=z^4-1
    p=list(p)
    for i in range(len(p)-1,7,-1):
        c=p[i]; p[i]=0; p[i-4]+=c; p[i-8]-=c
    return tuple(p[:8]+[0]*(8-len(p)))
U=[red([0]*k+[1]) for k in range(24)]
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def mul(a,b):
    r=[0]*15
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return red(r)
def conj(a):
    r=(0,)*8
    for i,x in enumerate(a):
        if x: r=add(r,tuple(x*y for y in U[-i%24]))
    return r
def cr(a,b): return sub(mul(conj(a),b),mul(a,conj(b)))   # 2i*(a x b)
def poly(n,p,d):  # vertices of the n-gon, first vertex p, first edge direction d (units of 15 deg), ccw
    V=[p]
    for i in range(n): V.append(add(V[-1],U[(d+i*24//n)%24]))
    assert V[-1]==p; return V[:-1]
class Lat:
    def __init__(s,a,b):
        s.a,s.b=a,b
        a,b=list(a)+[1,0],list(b)+[0,1]   # hermite form with transform
        i=0
        while a[i]==0 and b[i]==0: i+=1
        while b[i]:
            q=a[i]//b[i]; a,b=b,[x-q*y for x,y in zip(a,b)]
        j=i+1
        while b[j]==0: j+=1
        s.r=[(i,a),(j,b)]; assert j<8
    def red(s,v):
        v=list(v)+[0,0]
        for i,r in s.r:
            q=v[i]//r[i]; v=[x-q*y for x,y in zip(v,r)]
        return tuple(v[:8]),(-v[8],-v[9])     # v = rep + m a + n b
def tiling(T,a,b):   # T list of (n,p,d). returns nb[t][k]=(t',k',offset) after full checks
    L=Lat(a,b); E={}; ang={}; A=(0,)*8
    for t,(n,p,d) in enumerate(T):
        V=poly(n,p,d)
        for i in range(n):
            r,o=L.red(V[i]); key=(r,(d+i*24//n)%24)
            if key in E: raise ValueError('directed edge twice')
            E[key]=(t,i,o); A=add(A,cr(V[i],V[(i+1)%n]))
            ang.setdefault(r,[]).append(((d+i*24//n)%24,12-24//n))
    for r,L_ in ang.items():
        w=[(s+j)%24 for s,m in L_ for j in range(m)]
        if sorted(w)!=list(range(24)): raise ValueError('vertex not closed once')
    c=tuple(2*x for x in cr(a,b))
    if A!=c and A!=tuple(-x for x in c): raise ValueError('area')
    nb=[]
    for t,(n,p,d) in enumerate(T):
        V=poly(n,p,d); R=[]
        for i in range(n):
            r,o=L.red(V[(i+1)%n]); key=(r,(d+i*24//n+12)%24)
            if key not in E: raise ValueError('edge without partner')
            t2,k2,o2=E[key]; R.append((t2,k2,(o[0]-o2[0],o[1]-o2[1])))
        nb.append(R)
    st=[0];seen={0}
    while st:
        for t2,_,_ in nb[st.pop()]:
            if t2 not in seen: seen.add(t2); st.append(t2)
    if len(seen)!=len(T): raise ValueError('not connected')
    return nb
def hnf(vs):
    B=[]
    vs=[list(v) for v in vs if any(v)]
    x=[v for v in vs]
    if not x: return []
    a=[0,0]
    rest=0
    from math import gcd
    for v in x:
        v=v[:]
        while v[0]:
            q=a[0]//v[0]; a=[a[0]-q*v[0],a[1]-q*v[1]]; a,v=v,a
        rest=gcd(rest,abs(v[1]))
    if a[0]<0: a=[-a[0],-a[1]]
    if a[0]==0: return [None,rest] if rest else []
    if rest: a[1]%=rest
    return [a,rest]
def roll(nb,F):   # returns (best covered fraction of tile orbits*cosets, roller?)
    n=[len(x) for x in nb]; seen={}; best=(-1,False,None)
    for t0 in range(len(nb)):
        for f0 in range(len(F)):
            if len(F[f0])!=n[t0]: continue
            for i0 in range(n[t0]):      # tile edge k lies on face edge k+i0
                if (t0,f0,i0) in seen: continue
                pot={(t0,f0,i0):(0,0)}; seen[(t0,f0,i0)]=1; st=[(t0,f0,i0)]; per=[]
                while st:
                    s=st.pop(); t,f,i=s; o=pot[s]
                    for k in range(n[t]):
                        g,j=F[f][(k+i)%n[t]]; t2,k2,d=nb[t][k]
                        if n[t2]!=len(F[g]): continue
                        s2=(t2,g,(j-k2)%n[t2]); o2=(o[0]+d[0],o[1]+d[1])
                        if s2 in pot:
                            q=pot[s2]; per.append((o2[0]-q[0],o2[1]-q[1]))
                        else: pot[s2]=o2; seen[s2]=1; st.append(s2)
                H=hnf(per)
                if len(H)<2 or H[0] is None or not H[1]: continue
                (p,q),r=H[0],H[1]; idx=p*r; cov=[set() for _ in nb]
                for (t,f,i),(x,y) in pot.items():
                    m=x//p; cov[t].add((x-m*p,(y-m*q)%r))
                c=sum(map(len,cov)); fr=c/(idx*len(nb)); ok=c==idx*len(nb)
                if fr>best[0]: best=(fr,ok,(idx,len(pot)))
                assert not ok or best[1]
    return best
def fill(T,a,b,rule):  # put rule polygons over open edges
    L=Lat(a,b)
    ch=True
    while ch:
        ch=False; E=set()
        for n,p,d in T:
            V=poly(n,p,d)
            for i in range(n): E.add((L.red(V[i])[0],(d+i*24//n)%24))
        for n,p,d in list(T):
            V=poly(n,p,d)
            for i in range(n):
                dd=(d+i*24//n+12)%24
                if (L.red(V[(i+1)%n])[0],dd) not in E: T.append((rule(n,i),V[(i+1)%n],dd)); ch=True; break
            if ch: break
    return T
Z=(0,)*8
def uniform():
    R={}
    R['3^6']=(fill([(3,Z,0)],U[0],U[4],lambda n,i:3),U[0],U[4])
    R['4^4']=([(4,Z,0)],U[0],U[6])
    R['6^3']=([(6,Z,0)],add(U[0],U[4]),add(U[4],U[8]))
    tr=lambda n,k,m:sub(poly(n,Z,0)[k],poly(n,Z,0)[(k+m)%n])
    a,b=tr(12,0,7),tr(12,2,7); R['3.12.12']=(fill([(12,Z,0)],a,b,lambda n,i:3),a,b)
    a,b=tr(8,0,5),tr(8,2,5); R['4.8.8']=(fill([(8,Z,0)],a,b,lambda n,i:4),a,b)
    a,b=add(tr(12,0,7),U[-6%24]),add(tr(12,2,7),U[-2%24]); R['4.6.12']=(fill([(12,Z,0)],a,b,lambda n,i:(4 if i%2==0 else 6) if n==12 else 0),a,b)
    return R
