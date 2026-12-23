# Theorem A: the seven tilings and the eleven rollers. Reads the tiles and periods from the figures of gm67.tex, compares them with
# tilings/theorem_A_tilings.txt, checks every tiling exactly, and builds the components of the rolling graph modulo the periods.
from rollers_lib import *
names=['J45_J46','snub_cube','J55','J49','J36','J35','J18']; TX=dict(zip(names,fromtex())); D=fromfile(); TT={}
assert list(D)==names and len(fromtex())==7
print('figures of gm67.tex equal the data file:',all(sorted(TX[n][0])==sorted(D[n][0]) and TX[n][1:]==D[n][1:] for n in names))
print('Table 1: tiles, triangles, squares, hexagons, vertices, periods; vertex types; orbits of vertices')
for n in names:
    tl,A,B=D[n]; T=Tiling(tl,A,B); TT[n]=T; c=Counter(T.sizes); k,o=orbits(T)
    ty=Counter()
    for x,m in T.types.items(): ty[min(tuple(w[i:]+w[:i]) for w in (list(x),list(x)[::-1]) for i in range(len(x)))]+=m
    print(f'{n:9s} {len(tl)} {c[3]} {c[4]} {c[6]} {T.V}',A,B,'| types',{'.'.join(map(str,x)):m for x,m in ty.items()},'| orbits',k,dict(o) if k<10 else '')
S={'J45':gyro(4,'c','c',0),'J46':gyro(5,'c','c',0),'snub cube':snub(),'J55':augprism(6,[0,3]),'J49':augprism(3,[0]),
 'J35':elong(3,'c',0),'J36':elong(3,'c',1),'J18':elong(3,None,0)}
other={'J45':gyro(4,'c','c',1),'J46':gyro(5,'c','c',1),'snub cube':mirror(S['snub cube'])}
def show(s,P,t,T,tag=''):
    r=report(P,T); f=r[0][0]; n=len(T.sizes)
    v='PLANE ROLLER' if f==1 else f'not a plane roller, best component meets {f*n} of {n} tiles per cell' if f!=-1 else 'not a plane roller, no component has rank 2'
    print(f'{tag}{s} on {t}: {v}; classes met {r[0][1]} of {n}; placements mod L {r[1]}; index of M {r[2]}',flush=True)
P36=prod(3,6); P63=prod(6,3)
print('Table 3: placements modulo L of a component that meets every tile, index of M')
for s,t in [('J45','J45_J46'),('J46','J45_J46'),('snub cube','snub_cube'),('J55','J55'),('J49','J49'),('J36','J36'),('J35','J35'),('J18','J18')]:
    show(s,S[s],t,TT[t])
    if s in other and s!='snub cube': show(s+', other hand',other[s],t,TT[t])
show('snub cube',S['snub cube'],'prod(3,6)',P36); show('snub cube, other hand',other['snub cube'],'prod(6,3)',P63)
print('Solids that are not plane rollers on a tiling (controls)')
show('snub cube, other hand',other['snub cube'],'snub_cube',TT['snub_cube']); show('snub cube',S['snub cube'],'prod(6,3)',P63)
show('J35',S['J35'],'J36',TT['J36']); show('J36',S['J36'],'J35',TT['J35'])
show('rhombicuboctahedron',rco(),'J45_J46',TT['J45_J46']); show('J57',augprism(6,[0,2,4]),'J18',TT['J18'])
tl,A,B=D['J45_J46']
for w,bad in (('one tile moved',[(tl[0][0],add(tl[0][1],(1,0,0,0)),tl[0][2])]+tl[1:]),('one tile removed',tl[1:]),('one tile twice',tl+[tl[0]])):
    try: Tiling(bad,A,B); print('CONTROL FAILED',w)
    except ValueError as e: print('control rejected,',w+':',e)
