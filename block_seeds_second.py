"""Lemma 8.6, seeds of the second program: writes block_seeds/second.txt (all words of Table 5 for the sizes of Table 6, both rows of five blocks,
and the seeds at a vertex or triangle, with the assumptions of each search) and block_seeds/second_control.txt. Format: see block_search_second/main.go."""
import os
from block_words_second import words
def mulz(p): return (-p[3],p[0],p[1]+p[3],p[2])
Z=[(1,0,0,0)]
for i in range(11): Z.append(mulz(Z[-1]))
add=lambda a,b:tuple(x+y for x,y in zip(a,b))
def canon(n,p,k):
    r=[];q=p
    for j in range(n):
        d=(k+j*12//n)%12; r.append((n,q,d)); q=add(q,Z[d])
    return min(r)
class Seed:
    def __init__(s): s.t=set()
    def tile(s,n,p,k): s.t.add(canon(n,p,k%12))
    def fan(s,v,d,ns):          # tiles round v, ccw from direction d
        for n in ns: s.tile(n,v,d); d+=2 if n==3 else 3
        return d
    def over(s,p,d): s.tile(3,add(p,Z[d%12]),d+6)   # triangle on the right of the edge from p in direction d
def corner(s,v,k,c):            # k=0 BL,1 BR,2 TR,3 TL; c=1: vertical edge live
    first=(k%2==0)==(c==1)      # is the first edge ccw after the rectangle the live one
    s.fan(v,3*k+3,(3,4,3,3) if first else (3,3,4,3))
def rect(w,h,c):
    s=Seed();pt=lambda x,y:(x,0,0,y)
    for x in range(w):
        for y in range(h): s.tile(4,pt(x,y),0)
    for x in range(w): s.over(pt(x,0),0); s.over(pt(x+1,h),6)
    for y in range(h): s.over(pt(w,y),3); s.over(pt(0,y+1),9)
    for k,v in enumerate((pt(0,0),pt(w,0),pt(w,h),pt(0,h))): corner(s,v,k,int(c[k]))
    return s
def rows(first,n=5,depth=6):
    s=Seed();tl=(0,0,0,0);top=first   # top choice (equal at both upper corners) of the rectangles, alternating
    for i in range(n):
        g=lambda x,y:add(tl,(x,0,0,-y))
        for x in range(2):
            for y in range(1,depth+1): s.tile(4,g(x,y),0)
            s.over(g(x+1,0),6)
        for y in range(depth): s.over(g(0,y),9); s.over(g(2,y+1),3)
        corner(s,g(2,0),2,top);corner(s,g(0,0),3,top)
        tl=add(g(2,0),Z[11 if top else 1]);top=1-top
    return s
def dump(fn,L):   # L: name, seed, assumptions of the search
    with open('block_seeds/%s.txt'%fn,'w',newline='\n') as f:
        for name,s,a in L:
            f.write('seed %s %s\n'%(name,a))
            for n,p,k in sorted(s.t): f.write('%d %d %d %d %d %d\n'%(n,*p,k))
    print('block_seeds/%s.txt'%fn,len(L),'seeds')
def rl(w,h,a): return [('%dx%d-%s'%(w,h,c),rect(w,h,c),a) for c in words(w,h)]
O=(0,0,0,0)
def cornervertex():             # ccw from 0: square A (0..3), triangle 60 zone (3..5), square B (5..8), two triangles (8..12)
    s=Seed();s.fan(O,0,(4,3,4,3,3));return s
def main():
    os.makedirs('block_seeds',exist_ok=True)
    a='4x4 3x6';L=[('row-0011-first',rows(1),a),('row-1100-first',rows(0),a)]
    for w,h in (3,5),(2,5),(2,6),(1,4),(2,4),(3,4): L+=rl(w,h,a)
    for w,h in (2,2),(3,3),(1,3),(2,3): L+=rl(w,h,'1x4')
    # two 1x2 at a vertex: one block has edges there in directions 0 (zone of 120 degrees) and 3 (60), the other in 5 (60) and 8 (120)
    a='1x3 2x2'
    for d in (0,3):
        for b in (5,8):
            s=cornervertex()
            s.tile(4,Z[d],0)                      # square next to the first one in direction d
            q=Z[b]; s.tile(4,q,5)                 # square next to the second one in direction b
            L.append(('two-1x2-(%d,%d)'%(120 if d==0 else 60,60 if b==5 else 120),s,a))
    s=Seed();s.tile(3,O,0)
    p=O
    for d in (0,4,8): s.tile(4,add(p,Z[d]),d+6); p=add(p,Z[d])
    L.append(('triangle-with-three-squares',s,a))
    s=Seed();s.fan(O,0,(3,)*6);L.append(('vertex-3^6',s,a+' tri3'))
    last=a+' tri3 hex'
    s=cornervertex()                              # both 1x1: all sides are triangles
    for ax,o in((0,O),(5,O)):
        p=o
        for d in(ax,ax+3,ax+6,ax+9): s.over(p,d); p=add(p,Z[d%12])
    L.append(('two-1x1',s,last))
    dump('second',L)
    dump('second_control',[('vertex-3^2.4.3.4-alone',cornervertex(),last)]+rl(1,2,last))
main()
