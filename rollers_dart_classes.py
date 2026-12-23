# Theorem A for J35 and J36: exact coordinates of the solids in Q(sqrt2,sqrt3), states up to rotations of the solid with lattice offsets.
import copy
import dart_classes_lib as L
Q,Fr=L.Q,L.Fr
# exact coordinates of J35 (top and bottom triangle equal) and J36 (turned by 60 degrees)
h=Fr(1,2); hexa=[(Q(1),Q(0)),(Q(h),Q(0,0,h)),(Q(-h),Q(0,0,h)),(Q(-1),Q(0)),(Q(-h),Q(0,0,-h)),(Q(h),Q(0,0,-h))]
def coords(name):
    off={'J35':0,'J36':1}[name]; V={}
    zt=Q(h)+Q(0,0,0,Fr(1,3))     # 1/2 + sqrt(2/3)
    for i,(x,y) in enumerate(hexa): V['u%d'%i]=(x,y,Q(h)); V['l%d'%i]=(x,y,Q(-h))
    # top vertex t_i is at 1/sqrt3 in the direction of the hexagon edge middle of the triangle edge (2i-1,2i)
    def tv(i,o):
        a=hexa[(2*i-1+o)%6]; b=hexa[(2*i+o)%6]; return ((a[0]+b[0])*Fr(1,3),(a[1]+b[1])*Fr(1,3))
    for i in range(3):
        x,y=tv(i,0); V['t%d'%i]=(x,y,zt); x,y=tv(i,off); V['s%d'%i]=(x,y,-zt)
    return V
for name in ('J35','J36'):
    V=coords(name); ks=list(V); ix={k:i for i,k in enumerate(ks)}
    F=[[ix[v] for v in f] for f in L.FACES[name]]
    L.check_solid([V[k] for k in ks],F)
    print(name,'solid exact ok: faces',len(F),'3-gons',sum(len(f)==3 for f in F),'4-gons',sum(len(f)==4 for f in F))
def tiling(fn):
    w=next(l for l in open('tilings/theorem_A_tilings.txt') if l.startswith(fn+' ')).split(); t=[x.split(':') for x in w[11:]]
    d={'lattice':[list(map(int,w[2:6])),list(map(int,w[6:10]))],'tiles':[[int(n),list(map(int,p.split(','))),int(k)] for n,p,k in t]}
    return L.Tiling(d['lattice'],d['tiles']),d
for fn in ('J36','J35'):
    T,d=tiling(fn); T.check()
    n=[t[0] for t in T.T]; print('tiling for',fn,'exact ok; tiles',len(n),'tri',n.count(3),'sq',n.count(4),'vertex classes',len(T.reps))
    vt={}
    for s in ('J35','J36','RCO','J40','J39','J19','J38'):
        best=[]
        for H,pot in L.components(T,L.NET[s]):
            r=L.full(T,H,pot); best.append((r[2],r[1],r[0],len(pot)))
        best.sort(reverse=True); print('  ',s,'components',len(best),'best (classes fully covered, classes met, index, states mod L):',best[:1],'PLANE ROLLER' if best[0][0]==len(n) else 'not a plane roller')
    # control: one tile moved / one tile dropped / a changed lattice
    for what in ('move','drop','lattice'):
        e=copy.deepcopy(d)
        if what=='move': e['tiles'][5][1][0]+=1
        if what=='drop': e['tiles'].pop()
        if what=='lattice': e['lattice'][0][0]+=1
        try: L.Tiling(e['lattice'],e['tiles']).check(); print('   control',what,'ACCEPTED (bad)')
        except AssertionError as x: print('   control',what,'rejected:',str(x)[:40])
