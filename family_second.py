# Theorem B, second program: base cases, (S1), (S2). snub_m is the hand H of the paper.
import strip_lib as L
S=L.solids(); M=S['snub_m']; N=S['snub']
print("base b: (snub_m on prod(3,b)) (snub on prod(b,3)) | controls snub on prod(3,b), snub_m on prod(b,3)")
for b in range(1,25):
    T,_=L.prod(3,b); T.check(); U,_=L.prod(b,3); U.check()
    print(b,L.rolls_over(M,T),L.rolls_over(N,U),'|',L.rolls_over(N,T),L.rolls_over(M,U),flush=True)
# one strip: parallelogram a x n with left and right walls (rows 0..n-1), plane patch, no periods used
def strip(a,n):
    ti=[];lab=[]
    for j in range(n):
        for i in range(a):
            p=L.add(L.scal(i,L.Z[0]),L.scal(j,L.Z[4])); ti+=[(p,0,3),(p,2,3)]; lab+=[(j,'t',i,0),(j,'t',i,1)]
        ti.append((L.add(L.scal(a,L.Z[0]),L.scal(j,L.Z[4])),1,4)); lab.append((j,'R'))
        ti.append((L.sub(L.scal(j,L.Z[4]),L.Z[1]),1,4)); lab.append((j,'L'))
    big=L.Lat([(10**6,0,0,0),(0,0,10**6,0)])
    return L.Tiling(big,ti),lab
T,lab=strip(3,40)
pos={l:t for t,l in enumerate(lab)}
def reach(P,start,lo,hi):
    seen={start};st=[start]
    while st:
        s=st.pop()
        for _,t2,c2,_ in L.moves(P,T,*s):
            if lo<=lab[t2][0]<=hi and (t2,c2) not in seen: seen.add((t2,c2)); st.append((t2,c2))
    return seen
sq=[c for c in range(M.ncls) if M.size[M.rep[c]]==4]; assert len(sq)==1; sq=sq[0]
tr=[c for c in range(M.ncls) if M.size[M.rep[c]]==3]
for nm,P in(('snub_m',M),('snub (control)',N)):
    j=20; res={}
    for d in range(5):
        bad=[ (i,o,c) for i in range(3) for o in(0,1) for c in tr if not any(lab[t][1] in'RL' and 1 for t,_ in reach(P,(pos[(j,'t',i,o)],c),j-d,j+d))]
        res[d]=len(bad)
    print(nm,"(S1) states of a row (of 24) that meet no wall within row distance d:",res)
    for w in'LR':
        print(nm,"(S2) wall",w,"shifts k with a walk through the rows between only:",[k for k in range(1,16) if (pos[(j+k,w)],sq) in reach(P,(pos[(j,w)],sq),j,j+k)])
