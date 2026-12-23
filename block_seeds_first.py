"""Lemma 8.6, seeds of the first program: writes block_seeds/first.txt (the 30 seeds of Table 6 in the order of the proof, with the assumptions
of each search), block_seeds/first_control.txt and block_seeds/first_control_J36.txt. Format: see block_search_first/main.go.
A block w x h with a word gives the squares of the block, the triangles along its sides and all tiles at its corners; one word for each
class under the symmetries of the rectangle (J39 has a mirror symmetry, so mirror images may be left out)."""
import os
from block_words_first import words
D=[(1,0,0,0)]
for i in range(11): d=D[-1];D.append((-d[3],d[0],d[1]+d[3],d[2]))
add=lambda p,q,k=1:tuple(a+k*b for a,b in zip(p,q))
def seed(w,h,f):
    T=[]
    V=lambda x,y:add(add((0,0,0,0),D[0],x),D[3],y)
    def put(n,v,d):
        vs=[];p=v
        for i in range(n): vs.append(p);p=add(p,D[(d+i*12//n)%12])
        k=(n,frozenset(vs))
        if k not in [(a,b) for a,b,_ in T]: T.append((n,frozenset(vs),'%d:%d,%d,%d,%d:%d'%(n,*v,d%12)))
    for x in range(w):
        for y in range(h): put(4,V(x,y),0)
    for x in range(w): put(3,V(x+1,0),6);put(3,V(x,h),0)
    for y in range(h): put(3,V(w,y+1),9);put(3,V(0,y),3)
    # corners: k=0 BL at V(0,0): free sector from 90 (left side) to 360 going ccw: vertical zone first (starts at dir 3), then square, then horizontal zone ending at 360
    for k,(v,st) in enumerate(((V(0,0),3),(V(w,0),6),(V(w,h),9),(V(0,h),0))):
        # sector of 270 degrees starts at direction st (ccw); first zone in it: k=0 vertical (left), k=1 horizontal (bottom), k=2 vertical (right), k=3 horizontal (top)
        firstvert=k in(0,2);c=f[k]=='1'          # c: the vertical zone has 60
        a1=60 if firstvert==c else 120           # angle of the first zone
        o=st
        for i in range(a1//60): put(3,v,o);o+=2
        put(4,v,o);o+=3
        for i in range((180-a1)//60): put(3,v,o);o+=2
    return ' '.join(t for _,_,t in T)
def canon(w,h,f):
    BL,BR,TR,TL=f;S=[f,BR+BL+TL+TR,TL+TR+BR+BL,TR+TL+BL+BR]
    if w==h: inv=lambda s:''.join('10'[int(c)] for c in s);S+=[inv(s[0]+s[3]+s[2]+s[1]) for s in S]
    return min(S)
def row(m,dep):   # upper ends of m blocks 2 x q side by side, words 0011 and 1100 in turn; the upper dep squares of each column
    T=[]
    def put(n,v,d):
        vs=[];p=v;d%=12
        for i in range(n): vs.append(p);p=add(p,D[(d+i*12//n)%12])
        if (n,frozenset(vs)) not in [(a,b) for a,b,_ in T]: T.append((n,frozenset(vs),'%d:%d,%d,%d,%d:%d'%(n,*v,d)))
    w=2;P=(0,0,0,0);R=[]
    for i in range(m):
        TL,TR=(1,1) if i%2==0 else (0,0)
        R.append((P,TL,TR));P=add(add(P,D[0],w),D[11] if TR else D[1])
    for i,(P,TL,TR) in enumerate(R):
        Q=add(P,D[0],w)
        for x in range(w):
            for y in range(dep): put(4,add(add(P,D[0],x),D[9],y+1),0)
            put(3,add(P,D[0],x),0)
        for y in range(dep): put(3,add(Q,D[9],y),9);put(3,add(P,D[9],y+1),3)
        # corner TR: free sector starts at direction 9 (right zone), then square, then top zone up to 180
        for v,st,c in ((Q,9,TR==1),(P,0,TL==0)): # c: first zone has 60 ; TL: first zone (from direction 0) is the top one, 60 iff TL=0
            o=st;a=1 if c else 2
            for _ in range(a): put(3,v,o);o+=2
            put(4,v,o);o+=3
            for _ in range(3-a): put(3,v,o);o+=2
    return ' '.join(t for *_,t in T)
TWO=[   # seeds at a vertex 3^2.4.3.4 with two blocks; the angles are those of the zones at the vertex on which the long sides lie
    ('two 1x2, (120,60)','3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9 4:-1,0,1,0:4 4:0,0,0,-1:9'),
    ('two 1x2, (120,120)','3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9 4:-1,0,1,0:4 4:1,0,0,0:9'),
    ('two 1x2, (60,60)','3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9 4:0,-1,0,0:4 4:0,0,0,-1:9'),
    ('two 1x2, (60,120)','3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9 4:0,-1,0,0:4 4:1,0,0,0:9'),
]
ISO='3:0,0,0,0:0 4:1,0,0,0:6 4:0,0,1,0:10 4:0,0,0,0:2'   # triangle with three squares
HEX='3:0,0,0,0:0 3:0,0,0,0:2 3:0,0,0,0:4 3:0,0,0,0:6 3:0,0,0,0:8 3:0,0,0,0:10'   # vertex 3^6
V11='3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9 3:-1,-1,1,0:1 3:0,-1,0,0:4 3:1,0,0,-1:6 3:1,0,0,0:9'   # two 1x1
VERTEX='3:0,0,0,0:0 3:0,0,0,0:2 4:0,0,0,0:4 3:0,0,0,0:7 4:0,0,0,0:9'   # vertex 3^2.4.3.4 alone
B12='4:0,0,0,0:0 4:1,0,0,0:0 3:1,0,0,0:6 3:2,0,0,0:6 3:1,0,0,1:0'   # one block 1x2 with its triangles along two sides
THREE='4:0,0,0,0:0 4:1,0,0,0:0 4:2,0,0,0:0'   # three squares in a row
def block(w,h,opt,but=()):
    for f in sorted({canon(w,h,g.strip('*')) for g in words(w,h)}):
        if f not in but: yield '%dx%d %s'%(w,h,f),opt,seed(w,h,f)
if __name__=='__main__':
    L=[]
    for w,h in (3,5),(2,5),(2,6),(1,4),(2,4),(3,4): L+=block(w,h,'4x4 3x6')
    L.append(('row of five blocks','4x4 3x6 centre=6.73,0.3',row(5,6)))
    for w,h in (2,2),(3,3),(2,3),(1,3): L+=block(w,h,'1x4',('0101',) if (w,h)==(2,3) else ())
    L.append(('2x3 0101','1x4 3x3',seed(2,3,'0101')))
    L+=[(n,'1x3 2x2',t) for n,t in TWO]+[('triangle with three squares','1x3 2x2',ISO),('vertex 3^6','1x3 2x2 noiso',HEX)]
    last='1x3 2x2 noiso nohex';L.append(('two 1x1',last,V11))
    C=[('vertex 3^2.4.3.4 alone',last,VERTEX),('one 1x2',last,B12)]
    J=[(n,'',t) for n,t in (('vertex 3^2.4.3.4 alone',VERTEX),('one 1x2',B12),('triangle with three squares',ISO),('two 1x1',V11),TWO[0],('three squares in a row',THREE))]
    os.makedirs('block_seeds',exist_ok=True)
    for fn,l in ('first',L),('first_control',C),('first_control_J36',J):
        open('block_seeds/%s.txt'%fn,'w',newline='\n').write(''.join('|'.join(x)+'\n' for x in l)); print('block_seeds/%s.txt'%fn,len(l),'seeds')
