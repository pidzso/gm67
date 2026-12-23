"""J39, and for controls J38 and J36: two cupolas and a prism, built from lists of faces without coordinates. Writes the darts of the faces modulo
the rotations of J39 and J36 to solids/bicupola_*.txt (number of classes, then for each class: size of the face, next class, class across the
edge) and compares the solids with those of solids/solids_first.json as maps; J39 against J38 is the control."""
import json
def build(k,gyro):
    n=2*k
    a=lambda i:('a',i%n); b=lambda i:('b',i%n); p=lambda j:('p',j%k); q=lambda j:('q',j%k)
    F=[tuple(p(j) for j in range(k)), tuple(q(-j) for j in range(k))]
    for i in range(n): F.append((b(i),b(i+1),a(i+1),a(i)))
    for j in range(k):
        F.append((a(2*j),a(2*j+1),p(j+1),p(j)))
        F.append((a(2*j-1),a(2*j),p(j)))
        s=2*j+(1 if gyro else 0)
        F.append((b(s+1),b(s),q(j),q(j+1)))
        F.append((b(s),b(s-1),q(j)))
    return F
def darts(F):
    D=[];nxt={};pos={}
    for f,vs in enumerate(F):
        m=len(vs)
        for i in range(m):
            e=(vs[i],vs[(i+1)%m]); assert e not in pos,(e,f); pos[e]=(f,i); D.append((f,i)); nxt[f,i]=(f,(i+1)%m)
    tw={}
    for (u,v),d in pos.items(): tw[d]=pos[v,u]
    return D,nxt,tw,{d:len(F[d[0]]) for d in D}
def autos(D,nxt,tw,size,mirror=False):
    # maps d0->each dart; mirror: nxt goes to inverse
    inv={v:k for k,v in nxt.items()}; d0=D[0]; res=[]
    for t in D:
        m={d0:t};st=[d0];ok=True
        while st and ok:
            d=st.pop()
            for g,h in ((nxt,inv if mirror else nxt),(tw,tw)):
                x,y=g[d],h[m[d]]
                if x in m: ok&=m[x]==y
                else: m[x]=y;st.append(x)
        if ok and all(size[d]==size[m[d]] for d in D): res.append(m)
    return res
def table(k,gyro):
    F=build(k,gyro);D,nxt,tw,size=darts(F)
    V={v for f in F for v in f}; assert len(V)-len(D)//2+len(F)==2
    A=autos(D,nxt,tw,size); B=autos(D,nxt,tw,size,True)
    orb={}
    for d in D: orb[d]=min(m[d] for m in A)
    reps=sorted(set(orb.values()),key=lambda d:(size[d],d)); idx={r:i for i,r in enumerate(reps)}
    T=[(size[r],idx[orb[nxt[r]]],idx[orb[tw[r]]]) for r in reps]
    return T,len(F),len(A),len(B)
def mapof(net):   # net: for each face the neighbours over its edges
    nx={};tw={};size={}
    for f,l in enumerate(net):
        for i,g in enumerate(l):
            assert l.count(g)==1
            nx[f,i]=(f,(i+1)%len(l)); tw[f,i]=(g,net[g].index(f)); size[f,i]=len(l)
    assert all(tw[tw[d]]==d for d in tw)
    return nx,tw,size
def iso(A,B,mirror):
    nx,tw,sz=A;n2,t2,s2=B
    if mirror: n2={v:k for k,v in n2.items()}
    if len(nx)!=len(n2): return 0
    d0=min(nx);c=0
    for t in n2:
        m={d0:t};st=[d0];ok=True
        while st and ok:
            d=st.pop()
            if sz[d]!=s2[m[d]]: ok=False
            for g,h in((nx,n2),(tw,t2)):
                x,y=g[d],h[m[d]]
                if x in m: ok&=m[x]==y
                else: m[x]=y;st.append(x)
        c+=ok
    return c
if __name__=='__main__':
    N=json.load(open('solids/solids_first.json'))
    for name,k,g in (('J39',5,1),('J38',5,0),('J36',3,1)):
        T,f,r,m=table(k,g); print(name,'faces',f,'rotations',r,'symmetries that reverse the orientation',m,'dart classes',len(T))
        if name!='J38': open('solids/bicupola_%s.txt'%name,'w',newline='\n').write('%d\n'%len(T)+''.join('%d %d %d\n'%t for t in T))
        D,nx,tw,sz=darts(build(k,g))
        for x in [name]+(['J38'] if name=='J39' else []):
            B=mapof([[y[0] for y in l] for l in N[x.lower()]['adj']])
            print(' ' if x==name else '  control:',name,'against',x,'of solids_first.json: isomorphisms',iso((nx,tw,sz),B,False),'and to the mirror image',iso((nx,tw,sz),B,True))
