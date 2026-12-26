"""Lemma 8.6: the rolls used by block_search_first against J39 and J36 built from coordinates; number of rotations and of symmetries that reverse
the orientation. Control: the rolls of J36 against the solid J39."""
import math,itertools,subprocess
def solid(n):
    r=.5/math.sin(math.pi/n);R=.5/math.sin(math.pi/2/n);h=math.sqrt(1-(R*math.cos(math.pi/2/n)-r*math.cos(math.pi/n))**2)
    P=[(R*math.cos((k+.5)*math.pi/n),R*math.sin((k+.5)*math.pi/n),z) for z in(.5,-.5) for k in range(2*n)]
    # top edge over the direction 0 ; bottom edge over the direction pi/n (gyro)
    P+=[(r*math.cos((2*k+1)*math.pi/n+a),r*math.sin((2*k+1)*math.pi/n+a),z) for z,a in((.5+h,0),(-.5-h,math.pi/n)) for k in range(n)]
    F=set();sub=lambda a,b:tuple(x-y for x,y in zip(a,b));dot=lambda a,b:sum(x*y for x,y in zip(a,b));cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    for i,j,k in itertools.combinations(range(len(P)),3):
        N=cr(sub(P[j],P[i]),sub(P[k],P[i]));v=[dot(N,sub(p,P[i])) for p in P]
        if all(x<1e-9 for x in v) or all(x>-1e-9 for x in v): F.add(frozenset(q for q,x in enumerate(v) if abs(x)<1e-9))
    fs=[]
    for f in F:
        f=list(f);c=[sum(P[i][k] for i in f)/len(f) for k in range(3)];a=sub(P[f[0]],c);b=cr(c,a);L=math.sqrt(dot(c,c)) # the solid is centrally balanced: outward normal has positive product with c
        N=cr(sub(P[f[1]],P[f[0]]),sub(P[f[2]],P[f[0]]));l=math.sqrt(dot(N,N));N=tuple(x/l*(1 if dot(N,c)>0 else -1) for x in N);b=cr(N,a)
        f.sort(key=lambda i:math.atan2(dot(b,sub(P[i],c)),dot(a,sub(P[i],c))))
        for x,y in zip(f,f[1:]+f[:1]): assert abs(math.dist(P[x],P[y])-1)<1e-9
        fs.append(tuple(f))
    E={(f[i],f[(i+1)%len(f)]):(k,i) for k,f in enumerate(fs) for i in range(len(f))}
    assert all((y,x) in E for x,y in E) and len(P)-len(E)//2+len(fs)==2
    return P,fs,E
def check(n,kind):
    P,fs,E=solid(n);tab={}
    for l in subprocess.run(['go','run','-C','block_search_first','.','-table','-solid',kind],capture_output=True,text=True,check=True).stdout.split('\n'):
        if l: a=list(map(int,l.split()));tab[tuple(a[:3])]=a[3:]
    nb=lambda k,i:E[(fs[k][(i+1)%len(fs[k])],fs[k][i])]
    typ={}
    top={k for k,f in enumerate(fs) if len({round(P[i][2],6) for i in f})==1}
    for k,f in enumerate(fs):
        if k in top: typ[k]=('A',None);continue
        nt=[nb(k,i)[0] for i in range(len(f))]
        if any(j in top for j in nt): i=next(i for i,j in enumerate(nt) if j in top);typ[k]=('E',(i+2)%4)
        elif len(f)==3: typ[k]=('T',next(i for i,j in enumerate(nt) if abs(sum(P[v][2] for v in fs[j]))<1e-6))
        else: typ[k]=('S',next(i for i,j in enumerate(nt) if len(fs[j])==3))
    # position: solid edge j of the face lies on tile edge (j+t) mod n ; code of a state
    # (the floor face is not reversed, so this is the mirror image of the solid; J39 and J36 are equal to their mirror images)
    def code(k,t):
        a,i=typ[k];m=len(fs[k])
        if a=='A': return (3,3) if m==3 else None
        return (m,{'E':0,'T':0,'S':4}[a]+(i+t)%m)
    bad=cnt=0
    for k,f in enumerate(fs):
        m=len(f)
        for t in range(m):
            c=code(k,t)
            if c is None: continue
            for i in range(m):
                k2,i2=nb(k,(i-t)%m);sz,ba,of=tab[c+(i,)]
                for e in range(len(fs[k2])): # the common edge is edge e of the neighbour tile
                    c2=code(k2,(e-i2)%len(fs[k2]));want=None if sz==0 else (sz,ba+(0 if of<0 else (e+of)%sz))
                    cnt+=1;bad+=c2!=want
    # symmetries as maps of vertices
    def sym(det):
        c=0
        for s in(1,-1):
            for a in range(4*n):
                w=a*math.pi/2/n*1.0
                # rotations about z ; half turns about horizontal axes ; and with a reflection
                for M in ([[math.cos(w),-math.sin(w)*s,0],[math.sin(w),math.cos(w)*s,0]],):
                    for z in(1,-1):
                        if s*z!=det: continue
                        Q=[(M[0][0]*p[0]+M[0][1]*p[1],M[1][0]*p[0]+M[1][1]*p[1],z*p[2]) for p in P]
                        c+=all(min(math.dist(q,p) for p in P)<1e-6 for q in Q)
        return c
    cn={a:sum(1 for x in typ.values() if x[0]==a) for a in 'ATES'}
    print('solid',{5:'J39',3:'J36'}[n],', rolls of',kind,': faces',cn,'; rolls compared',cnt,'; different',bad,'; rotations',sym(1),'; symmetries that reverse the orientation',sym(-1))
check(5,'J39');check(3,'J36');check(5,'J36')
