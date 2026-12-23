# Theorem B: base cases prod(3,b), and the statements (S1), (S2) on one strip with walls left and right.
from rollers_lib import *
S,N=snub()
def strip(R):
    T={} # name -> (n,o,k)
    e=U[4]
    for j in range(R):
        for i in range(3):
            o=add((i,0,0,0),tuple(j*x for x in e)); T['d',i,j]=(3,o,2); T['u',i,j]=(3,o,0)
        T['R',0,j]=(4,add((3,0,0,0),tuple(j*x for x in e)),1)
        # left wall: translate by -(a+z): right wall of the strip before, same row number
        T['L',0,j]=(4,sub(add((3,0,0,0),tuple(j*x for x in e)),add((3,0,0,0),U[1])),1)
    ed={}
    for t,x in T.items():
        v,d=shape(*x)
        for i in range(len(v)): assert (v[i],d[i]) not in ed; ed[v[i],d[i]]=(t,i)
    nb={}
    for t,x in T.items():
        v,d=shape(*x); nb[t]=[ed.get((v[(i+1)%len(v)],(d[i]+6)%12)) for i in range(len(v))]
    return T,nb
def reach(T,nb,st,rows):
    seen={st}; q=[st]
    while q:
        t,g,a=q.pop(); m=T[t][0]
        for j in range(m):
            w=nb[t][j]
            if w is None or w[0][2] not in rows: continue
            t2,j2=w; g2,e2=N[g][(a-j)%m]
            if S[g2]!=T[t2][0]: continue
            s=(t2,g2,(e2+j2)%S[g2])
            if s not in seen: seen.add(s); q.append(s)
    return seen
def run(P,tag):
    global S,N
    S,N=P; T,nb=strip(20)
    s1=all(any(x[0][0] in 'LR' for x in reach(T,nb,(t,f,i),range(6,11))) for t in T if t[2]==8 and t[0] in 'ud' for f in range(len(S)) if S[f]==3 for i in range(3))
    s2={}
    for w in 'LR':
        f=[x for x in range(len(S)) if S[x]==4][0]
        r=reach(T,nb,((w,0,5),f,0),range(5,13)); s2[w]=[k for k in range(6,13) if any(x[0]==(w,0,k) for x in r)]
    print(tag,'S1',s1,'S2 rows reachable from 5 within rows 5..12:',s2)
for b in range(1,25):
    s=snub(); r=report(s,prod(3,b)); m=report(mirror(s),prod(3,b)); f=lambda x:'PLANE ROLLER' if x[0][0]==1 else 'not a plane roller'
    print(f'prod(3,{b}), {len(prod(3,b).sizes)} tiles: hand H {f(r)}; control, other hand: {f(m)}',flush=True)
run(snub(),'hand H:'); run(mirror(snub()),'control, other hand:')
