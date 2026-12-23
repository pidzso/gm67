# Theorem 7.1, Step 2 of the proof: which blocks p x q (p<=2) can have every square met by a state E of index t.
# Direct simulation from the solid: E on a square, direction up, index = squares to the end in direction up;
# E is live if a side neighbour is a triangle; otherwise it must stand over a belt (row of D/D' below the block side).
# A belt of C has a live neighbour; at most ONE belt in C has l>1 and exactly one live neighbour.
import itertools
def feasible(p,q,t,exc=1):
    cells=[(x,y) for x in range(p) for y in range(q)]
    base=set(); single={}          # single[belt]=cells covered by that belt with exactly one live neighbour
    for (dx,dy) in [(0,1),(0,-1),(1,0),(-1,0)]:
        L=q if dx else p           # length of the bottom side
        for (x,y) in cells:
            idx=(q-y if dy>0 else y+1) if dy else (p-x if dx>0 else x+1)
            if idx!=t: continue
            depth=q if dy else p
            pos=y if dx else x      # position along the bottom side, 0-based
            live=pos==0 or pos==L-1
            if live: base.add((x,y)); continue   # possible without looking at its belt (only relaxes)
            if idx!=depth: continue               # a dead end not over a belt: not in C
            par=pos%2; ends={0,L-1}; n=sum(e%2==par for e in ends)
            if n==0: continue
            if n==2: base.add((x,y))
            else: single.setdefault((dx,dy,par),set()).add((x,y))
    rest=set(cells)-base
    return any(rest<=set().union(*c) if c else not rest for r in range(exc+1) for c in itertools.combinations(single.values(),r))
Q=60
for t in range(1,Q+1):
    f=[(p,q) for p in (1,2) for q in range(p,Q+1) if feasible(p,q,t)]
    odd=[b for b in f if b[0]%2 or b[1]%2]
    if t<=2: print('t',t,'blocks',f,'with an odd side',odd)
    else: assert not f,(t,f)
    if t==1: assert f==[(1,1),(1,2),(2,2)]
    if t==2: assert odd==[(1,2),(2,3),(2,5)]
print('t = 3..',Q,': no block')
# control: with two exceptional belts allowed the size 1x4 for t=1 must appear, so the bound "one" is really used
c=[(p,q) for p in (1,2) for q in range(p,Q+1) if feasible(p,q,1,2)]
print('control, two single belts allowed, t=1:',c[:6]); assert (1,4) in c
