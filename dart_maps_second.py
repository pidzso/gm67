# Theorem 5.3, second program: maps from {3,4}-parts to the dart CLASSES of the target (quotient by the coarsest class partition)
import strip_lib as L
S=L.solids()
class Q:
    def __init__(s,X):
        n=X.ncls; s.size=[X.size[X.rep[c]] for c in range(n)]; s.next=[None]*n; s.twin=[None]*n
        for d in range(len(X.size)):
            c=X.cls[d]
            for tab,e in((s.next,X.next[d]),(s.twin,X.twin[d])):
                assert tab[c] in(None,X.cls[e]); tab[c]=X.cls[e]
def main_part(X):
    best=set()
    for d0 in range(len(X.size)):
        if X.size[d0]!=4: continue
        P={d0};st=[d0]
        while st:
            d=st.pop()
            for e in(X.next[d],X.twin[d]):
                if X.size[e] in(3,4) and e not in P: P.add(e); st.append(e)
        if len(P)>len(best): best=P
    return best
def maps(X,P,Y):
    d0=min(P); n=0
    for y0 in range(len(Y.size)):
        m={d0:y0};st=[d0];ok=X.size[d0]==Y.size[y0]
        while st and ok:
            d=st.pop(); y=m[d]
            for e,f in((X.next[d],Y.next[y]),(X.twin[d],Y.twin[y])):
                if e in P:
                    if X.size[e]!=Y.size[f] or m.get(e,f)!=f: ok=False;break
                    if e not in m: m[e]=f; st.append(e)
        if ok:
            assert set(m)==P and all(X.size[d]==Y.size[m[d]] and m[X.next[d]]==Y.next[m[d]] and (X.twin[d] not in P or m[X.twin[d]]==Y.twin[m[d]]) for d in P)
            n+=1
    return n
for y in('RCO','prism','J7'):
    print('to classes of',y,{x:maps(S[x],main_part(S[x]),Q(S[y])) for x in('J19','J20','J38','J39','J40','J41','J21','J42','J43','J7','J9','cubo')})
