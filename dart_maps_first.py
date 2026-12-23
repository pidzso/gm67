# Theorem 5.3: maps from the parts of the solids made of triangles and squares to the dart classes of the rhombicuboctahedron.
import dart_classes_lib as L
R=L.NET['RCO']; c=L.coarse(R,(3,4)); K=sorted(set(c.values()))
nx={};tw={};sz={}
for (f,i),k in c.items():
    n=len(R[f])
    for d,v in ((nx,c[f,(i+1)%n]),(tw,c[R[f][i]]),(sz,n)): assert d.get(k,v)==v; d[k]=v
print('RCO dart classes',len(K),[(k,sz[k],'next',nx[k],'twin',tw[k]) for k in K])
def parts(net):
    seen={}; out=[]
    for f in range(len(net)):
        if len(net[f]) in (3,4) and f not in seen:
            st=[f]; seen[f]=1; p=[]
            while st:
                a=st.pop(); p.append(a)
                for g,j in net[a]:
                    if len(net[g]) in (3,4) and g not in seen: seen[g]=1; st.append(g)
            out.append(p)
    return out
for X in ('RCO','J19','J20','J38','J39','J40','J41','J35','J36'):
    net=L.NET[X]
    for p in parts(net):
        if not any(len(net[f])==4 for f in p): print(X,'part of',len(p),'triangle(s) only: next to a square',any(len(net[g])==4 for f in p for g,_ in net[f])); continue
        cnt=0; sols=set()
        for k in K:
            m={(p[0],0):k}; st=[(p[0],0)]; ok=sz[k]==len(net[p[0]])
            while st and ok:
                f,i=st.pop(); k0=m[f,i]; n=len(net[f]); todo=[((f,(i+1)%n),nx[k0])]
                if len(net[net[f][i][0]]) in (3,4): todo.append((net[f][i],tw[k0]))
                for d,v in todo:
                    if sz[v]!=len(net[d[0]]) or m.get(d,v)!=v: ok=False;break
                    if d not in m: m[d]=v; st.append(d)
            if ok: sols.add(tuple(sorted(m.items())))
        tt=sum(len(net[f])==3 and len(net[g])==3 for f in p for g,_ in net[f])
        print(X,'part with',len(p),'faces: maps to the RCO dart classes:',len(sols),' triangle-triangle edges in part:',tt//2)
