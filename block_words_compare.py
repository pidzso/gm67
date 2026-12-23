"""Lemma 8.3: the words of the two programs for all sizes w <= 7, w <= h <= 11, against each other and against Table 5.
Control: the second program with the solid J36, a plane roller, gives other words."""
import block_words_first as F, block_words_second as S
A='0101 0110 1001 1010';O='0101 1010';E='0110 1001';B='0000 0011 1100 1111'
def table5(w,h):
    t={(1,3):A,(1,4):A,(3,4):A,(3,5):O,(2,2):'0000 0011 0110 1001 1100 1111',(2,3):'0000 0001 0010 0011 0100 0101 1000 1010 1100',(2,5):'0000',
       (3,3):'0011 0101 0110 1001 1010 1100'}
    if (w,h) in t: return t[w,h].split()
    if w==1: return (O if h%2 else E).split()
    if w==2 and h%2==0: return B.split()
    return []
Z=[(w,h) for w in range(1,8) for h in range(w,12)]
one={z:[x.strip('*') for x in F.words(*z)] for z in Z}
two={z:S.words(*z) for z in Z}
print('sizes',len(Z),'; both programs differ at',sum(one[z]!=two[z] for z in Z))
T=[z for z in Z if z[1]>=3 or z==(2,2)]
print('sizes of Table 5',len(T),'; programs and table differ at',sum(one[z]!=table5(*z) for z in T))
S.load(3,1)
c={z:S.words(*z) for z in Z}
print('control, second program with J36: differs from the first at',sum(one[z]!=c[z] for z in Z),'sizes')
