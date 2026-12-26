"""Lemma 8.3 (Table 5), second program: blocks w x h of squares with the words for which pieces with an exit cover all squares and all boundary
edges that are not live, from the dart classes of the solid (solids_bicupola.py). It also counts the pieces of 1 x h with exits at both ends,
as used in the proof of Lemma 8.7. usage: python block_words_second.py: all sizes w <= 8, w <= h <= 14
The floor face is not reversed, so the rolls are those of the mirror image of the solid; J39 and J36 are equal to their mirror images."""
import itertools
from solids_bicupola import table
def load(k,gyro):
    global T,size,nx,tw,SQ
    T=table(k,gyro)[0]
    size=[t[0] for t in T];nx=[t[1] for t in T];tw=[t[2] for t in T]
    SQ=[d for d in range(len(T)) if size[d]==4]
load(5,1)          # J39
STEP=[(0,-1),(1,0),(0,1),(-1,0)]  # edge 0 bottom,1 right,2 top,3 left (ccw)
def pieces(w,h):
    seen=set();out=[]
    for x in range(w):
     for y in range(h):
      for s in SQ:
        if (x,y,s) in seen: continue
        seen.add((x,y,s));st=[(x,y,s)];sq=set();ed=set()
        while st:
            X,Y,d=st.pop();sq.add((X,Y))
            for e in range(4):
                t=tw[d];nX,nY=X+STEP[e][0],Y+STEP[e][1]
                if 0<=nX<w and 0<=nY<h:
                    if size[t]==4:
                        # neighbour's edge e+2 carries t; edge 0 = advance by (4-(e+2))%4
                        u=t
                        for _ in range((2-e)%4): u=nx[u]
                        if (nX,nY,u) not in seen: seen.add((nX,nY,u));st.append((nX,nY,u))
                elif size[t]==3: ed.add((X,Y,e))
                d=nx[d]
        out.append((sq,ed))
    return out
def live(w,h,c):
    BL,BR,TR,TL=c
    return {(0,0,3 if BL else 0),(w-1,0,1 if BR else 0),(w-1,h-1,1 if TR else 2),(0,h-1,3 if TL else 2)}
def words(w,h):
    P=pieces(w,h);r=[]
    B={(x,0,0) for x in range(w)}|{(x,h-1,2) for x in range(w)}|{(0,y,3) for y in range(h)}|{(w-1,y,1) for y in range(h)}
    for c in itertools.product((0,1),repeat=4):
        L=live(w,h,c);S=set();E=set()
        for sq,ed in P:
            if ed&L: S|=sq;E|=ed
        if len(S)==w*h and B-L<=E: r.append(''.join(map(str,c)))
    return r
def both(h,c):   # pieces of 1 x h with the word c that have an exit at the bottom and one at the top
    L=live(1,h,c); return sum(1 for s,e in pieces(1,h) if any(l[1]==0 for l in e&L) and any(l[1]==h-1 for l in e&L))
if __name__=='__main__':
    for w in range(1,9):
        for h in range(w,15): print('%dx%d'%(w,h),*(words(w,h) or ['none']))
    for h in (5,7,9): print('1x%d: pieces with exits at both ends, word 0101: %d ; control, word 1111: %d'%(h,both(h,(0,1,0,1)),both(h,(1,1,1,1))))
