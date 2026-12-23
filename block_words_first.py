"""Lemma 8.3 (Table 5), first program: the words of a w x h block of squares (w wide, h high) for J39.
States up to rotations of the solid: ('E', down side) and ('S', F side); sides 0 bottom, 1 right, 2 top, 3 left; T in the comments is the kind F.
Rolls: E(d): down -> S with E over that edge, i.e. S(T side = d) on the neighbour; sides (d+-1) -> T only; up blocked.
S(t): over t -> T; over t+2 -> E(down = side towards S); over t+-1 -> S(t+2).
A word has the digits of the corners bottom left, bottom right, top right, top left: 0 if the horizontal edge is live, 1 if the vertical one.
Printed are the words for which the pieces with an exit cover all squares and all boundary edges that are not live; * marks an edge live by
both its ends (a triangle with three squares beside it). usage: python block_words_first.py H: all sizes w <= 7, w <= h <= H"""
import sys,itertools
DX=((0,-1),(1,0),(0,1),(-1,0))
def pieces(w,h):
    ins=lambda x,y:0<=x<w and 0<=y<h
    adj={};bd={}
    for x in range(w):
        for y in range(h):
            for i in range(4):
                # E(i)
                s=(x,y,'E',i);adj.setdefault(s,[]);bd[s]=[]
                X,Y=x+DX[i][0],y+DX[i][1]
                if ins(X,Y): adj[s].append((X,Y,'S',i));adj.setdefault((X,Y,'S',i),[]).append(s)
                for e in ((i+1)%4,(i+3)%4):
                    X,Y=x+DX[e][0],y+DX[e][1]
                    if not ins(X,Y): bd[s].append((x,y,e))
                s=(x,y,'S',i);adj.setdefault(s,[]);bd[s]=[]
                X,Y=x+DX[i][0],y+DX[i][1]
                if not ins(X,Y): bd[s].append((x,y,i))
                for e in ((i+1)%4,(i+3)%4):
                    X,Y=x+DX[e][0],y+DX[e][1]
                    if ins(X,Y): adj[s].append((X,Y,'S',(i+2)%4))
    seen=set();P=[]
    for s in sorted(adj):
        if s in seen: continue
        q=[s];seen.add(s)
        for a in q:
            for b in adj[a]:
                if b not in seen: seen.add(b);q.append(b)
        P.append((q,[c for a in q for c in bd[a]]))
    return P
def corners(w,h): # corner k: square, horizontal and vertical edge
    return [((0,0),(0,3)),((w-1,0),(0,1)),((w-1,h-1),(2,1)),((0,h-1),(2,3))]
def words(w,h):
    P=pieces(w,h);C=corners(w,h);out=[]
    bd={(x,y,e) for x in range(w) for y in range(h) for e in range(4) if not(0<=x+DX[e][0]<w and 0<=y+DX[e][1]<h)}
    for f in itertools.product((0,1),repeat=4):
        L={c[0]+(c[1][i],) for c,i in zip(C,f)};sq=set();ed=set()
        for q,B in P:
            b=set(B)
            if b&L: sq|={(a[0],a[1]) for a in q};ed|=b
        if len(sq)==w*h and ed|L>=bd: out.append(''.join(map(str,f))+('*' if len(L)<4 else ''))
    return out
if __name__=='__main__':
    n=int(sys.argv[1])
    for w in range(1,8):
        for h in range(w,n+1): print('%dx%d'%(w,h),*(words(w,h) or ['none']))
