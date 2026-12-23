# Dart classes of the parts made of triangles and squares, read from solids/solids_first.json; output solids/dart_table.txt
# One block per solid: name and number of classes, then for each class the face size, the next class and the class across the edge (-1: blocked).
import json
S=json.load(open('solids/solids_first.json'))
def darts(s):
    off={};D=[]
    for f,k in enumerate(s['size']):
        if k in (3,4): off[f]=len(D); D+=[[k,None,None,None,(f,i)] for i in range(k)]
    for d in D:
        f,i=d[4];k=d[0];g,j=s['adj'][f][i]
        assert s['adj'][g][j]==[f,i]
        d[1]=off[f]+(i+1)%k; d[2]=off[f]+(i-1)%k; d[3]=off[g]+j if g in off else -1
    return D
def parts(D):
    seen=set();P=[]
    for s in range(len(D)):
        if s in seen: continue
        q=[s];seen.add(s)
        for d in q:
            for e in (D[d][1],D[d][3]):
                if e>=0 and e not in seen: seen.add(e);q.append(e)
        q.sort();P.append(q)
    return P
def classes(D,q):
    c={d:D[d][0] for d in q}
    while 1:
        k={d:(c[d],c[D[d][1]],c[D[d][3]] if D[d][3]>=0 else -1) for d in q}
        ix={v:i for i,v in enumerate(sorted(set(k.values())))}
        n={d:ix[k[d]] for d in q}
        if len(ix)==len(set(c.values())): break
        c=n
    # renumber so that classes of one face are consecutive
    m={};out=[]
    for d in q:
        if c[d] in m: continue
        e=d
        while c[e] not in m: m[c[e]]=len(m); e=D[e][1]
    Q=[None]*len(m)
    for d in q:
        r=(D[d][0],m[c[D[d][1]]],m[c[D[d][3]]] if D[d][3]>=0 else -1)
        assert Q[m[c[d]]] in (None,r); Q[m[c[d]]]=r
    return Q
if __name__=='__main__':
    out=[]
    for n in S:
        if not {3,4}<=set(S[n]['size']): continue
        D=darts(S[n]);i=0
        for q in parts(D):
            if len({D[d][0] for d in q})<2: continue
            Q=classes(D,q); out.append('%s%s %d'%(n,'.%d'%i if i else '',len(Q)));i+=1
            out+=['%d %d %d'%r for r in Q]
    open('solids/dart_table.txt','w',newline='\n').write('\n'.join(out)+'\n')
    print(sum(1 for x in out if not x[0].isdigit()),'parts written')
