# Lemma 5.2, second program: no vertex of a given type in a tiling by triangles and squares on which SOLID is a plane roller (exact
# coordinates in Z[zeta12]).
# usage: vertex36_second.py SOLID SEED RADIUS2 MAXNODES [nocut]   e.g. RCO 333333 100 200000
# grows a patch round the seed vertex at the incomplete vertex nearest to it; both shapes are tried at a free corner;
# cut only: sectors overlap at a vertex / a free gap of 30 degrees / some tile has no state in an open component (Lemma 4.4).
import sys,time
import dart_classes_lib as L
name,seed,R2,MAX=sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]); nocut='nocut' in sys.argv
size,prv,tw=L.states(L.NET[name],(3,4)); K=len(size)
by={n:[k for k in range(K) if size[k]==n] for n in (3,4)}
# rot[k][i] = class of the dart on tile edge i when class k sits on edge 0
rotc=[[k] for k in range(K)]
for k in range(K):
    for i in range(1,size[k]): rotc[k].append(prv[rotc[k][-1]])
back=[[None]*4 for _ in range(K)]   # dart class e on edge j -> class on edge 0
for k in range(K):
    for j in range(size[k]):
        back[rotc[k][j]][j]=k if back[rotc[k][j]][j] in (None,k) else 1/0
ang={3:2,4:3}
import math
XY=[(math.cos(math.pi*i/6),math.sin(math.pi*i/6)) for i in range(4)]
def nrm(v):
    x=sum(a*b[0] for a,b in zip(v,XY)); y=sum(a*b[1] for a,b in zip(v,XY)); return x*x+y*y
tiles=[]; nb=[]; occ={}; edge={}; order={}
nodes=0; maxt=0
def place(n,p,k):
    P=L.poly(n,p,k); a=ang[n]; m=(1<<a)-1
    for i in range(n):
        # interior sectors at P[i]: from direction of edge i, ccw
        w=(k+i*(12//n))%12; M=((m<<w)|(m<<w>>12))&4095
        if occ.get(P[i],0)&M:
            for j in range(i):
                w=(k+j*(12//n))%12; occ[P[j]]&=~(((m<<w)|(m<<w>>12))&4095)
            return None
        occ[P[i]]=occ.get(P[i],0)|M
    t=len(tiles); tiles.append((n,P,k)); nb.append([None]*n)
    for i in range(n):
        w=(k+i*(12//n))%12; edge[P[i],w]=(t,i)
        o=edge.get((P[(i+1)%n],(w+6)%12))
        if o: nb[t][i]=o; nb[o[0]][o[1]]=(t,i)
    return t
def remove():
    n,P,k=tiles.pop(); t=len(tiles); a=ang[n]; m=(1<<a)-1
    for i in range(n):
        w=(k+i*(12//n))%12; occ[P[i]]&=~(((m<<w)|(m<<w>>12))&4095)
        del edge[P[i],w]
        o=nb[t][i]
        if o: nb[o[0]][o[1]]=None
    nb.pop()
def gapbad(P):
    for p in P:
        f=~occ[p]&4095
        if f and f&~(((f<<1)|(f>>11))&4095)&~(((f>>1)|(f<<11))&4095): return True   # an isolated free sector
    return False
def alive():
    seen=[0]*len(tiles); st=[]
    for t,(n,P,k) in enumerate(tiles):
        fr=[i for i in range(n) if nb[t][i] is None]
        if fr:
            for s in by[n]:
                r=rotc[s]
                if any(tw[r[i]]>=0 for i in fr): seen[t]|=1<<s; st.append((t,s))
    while st:
        t,s=st.pop(); r=rotc[s]
        for i,o in enumerate(nb[t]):
            if o:
                e=tw[r[i]]
                if e>=0 and size[e]==tiles[o[0]][0]:
                    b=back[e][o[1]]
                    if not seen[o[0]]>>b&1: seen[o[0]]|=1<<b; st.append((o[0],b))
    return all(seen)
def pick():
    best=None
    for v,o in occ.items():
        if o and o!=4095:
            q=nrm(v)
            if q<=R2 and (best is None or (q+1e-9<best[0]) or (abs(q-best[0])<1e-9 and v<best[1])): best=(q,v)
    return best
deep=[0,None]
def rec():
    global nodes,maxt
    nodes+=1; maxt=max(maxt,len(tiles))
    if nodes>MAX: return 'CUT'
    b=pick()
    if b is None: return 'SURVIVES'
    if b[0]>deep[0]: deep[0]=b[0]
    v=b[1]; o=occ[v]
    w=next(w for w in range(12) if not o>>w&1 and o>>((w-1)%12)&1)
    for n in (4,3):
        t=place(n,v,w)
        if t is None: continue
        if not gapbad(tiles[t][1]) and (nocut or alive()):
            r=rec()
            if r!='DEAD': return r
        remove()
    return 'DEAD'
sys.setrecursionlimit(10000); w=0; t0=time.time()
for ch in seed: assert place(int(ch),(0,0,0,0),w) is not None; w=(w+ang[int(ch)])%12
r=rec()
print(name,seed,'radius^2',R2,'classes',K,'->',r,'nodes',nodes,'max tiles',maxt,'deepest incomplete vertex at',round(deep[0]**.5,2),'nocut' if nocut else '','%.0fs'%(time.time()-t0),flush=True)
if r=='SURVIVES': 
    print('   patch: tiles',len(tiles),'squares',sum(t[0]==4 for t in tiles))
