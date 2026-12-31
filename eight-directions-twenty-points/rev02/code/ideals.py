#!/usr/bin/env python3
"""Controls for the losses and the zero-slice argument, independent of the CSVs."""
from itertools import product
from functools import lru_cache
if not __debug__:raise RuntimeError("omit -O")
F=[sum(i.bit_count() for i in range(j)) for j in range(41)]
@lru_cache(None)
def D(a,t):
    if not t:return 0
    return max(F[b]+D(a,t-b) for b in range(1,min(a,t)+1))
def E(n,B):
    return {e for e in range(1,n) if e+F[n-e]+D(n-e,e)>=B}
def vec(I):
    return [sum(x>0 for x in w) for w in zip(*I)]
def valid(I):
    return all(y in I for x in I for y in product(*(range(a+1) for a in x)))
def bits(x):
    return frozenset((i,j) for i,a in enumerate(x) for j in range(a.bit_length()) if a>>j&1)
def audit(I):
    assert I and valid(I)
    v=vec(I);B=sum(v)
    n=len(I)
    J={bits(x) for x in I}
    assert len(J)==n and B<=sum(map(len,J))<=F[n]
    assert all(w-{x} in J for w in J for x in w)
    for i,e in enumerate(v):
        if not e:continue
        assert e in E(n,B)
        J={x for x in I if not x[i]}
        w=vec(J)
        assert sum(w)>=B-e-D(n-e,e)>=B-e-F[e]
        assert all((w[j]>0)==(v[j]>0) for j in range(len(v)) if j!=i)
    return v
def initial(n):
    return {tuple((j>>i)&1 for i in range(5)) for j in range(n)}
for n in range(1,20):
    assert sum(audit(initial(n)))==F[n]
for n in (8,15,16,17,18,19):
    print("PASS binary initial segment",n,"support",F[n],"positive frequencies",sorted(x for x in vec(initial(n)) if x))
assert {n:E(n,F[n]) for n in [8,15,16]}=={8:{4},15:{7},16:{8}}
# A repeated-power example attains positive frequency 18, with support strictly below F.
I={(i,0) for i in range(19)}
assert audit(I)==[18,0] and sum(len(bits(x)) for x in I)>18
I.remove((5,0))
assert not valid(I)
print("PASS repeated powers. REJECT missing predecessor in a pure power chain.")
# All lower ideals of size <=8 on three fixed coordinates by adjoining maximal terms.
C={frozenset({(0,0,0)})}
cnt=[]
for n in range(1,9):
    cnt.append(len(C))
    nxt=set()
    for I in C:
        audit(I)
        if n==8:continue
        for x in I:
            for j in range(3):
                y=tuple(q+(j==k) for k,q in enumerate(x))
                if y in I:continue
                J=I|{y}
                if valid(J):nxt.add(J)
    C=nxt
assert cnt==[1,3,6,13,24,48,86,160]
print("PASS all three-coordinate lower ideals through size eight:",*cnt)
p=(5,5,5,5,6,6,6,7);v=(1,)*4+(7,)*4
assert sum(map(min,p,v))==29 and sum(v)==32 and set(v)<=E(16,29)
assert not set(v)<=E(16,32)
print('REJECT using budget 29 with actual raw sum 32 at size sixteen.')
v=(0,0,4,4,7,7,7,7)
for p in [(6,6,7,7,7,7,7,8),(6,7,7,7,7,7,7,7)]:
    assert sum(map(min,p,v))==sum(v)==36 and set(v)<=(E(19,36)|{0})
    assert sum(p[-4:])<32
    assert 36-4-F[4]==28 and E(15,28)=={7}
    assert sum(x>0 for x in v)-1>F[15]//7
print('REJECT common-budget witness (0,0,4,4,7,7,7,7) as an ideal by survival in size fifteen.')

