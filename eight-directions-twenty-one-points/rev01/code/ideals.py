#!/usr/bin/env python3
"""Controls for the losses and the zero-slice argument, independent of the CSVs."""
from itertools import product
from functools import lru_cache
if not __debug__:raise RuntimeError("omit -O")
F=[sum(i.bit_count() for i in range(j)) for j in range(43)]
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
for n in range(1,21):
    assert sum(audit(initial(n)))==F[n]
for n in (8,15,16,17,18,19,20):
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
# Six genuine active coordinates, raw sum 38 survives. Ascending cap assignment
# to ascending frequencies maximizes the capped sum. Check all perms as well.
from itertools import permutations
I={x[:4]+(0,0) for x in initial(16)}
I.update({(0,0,0,0,1,0),(0,0,0,0,0,1),(0,0,0,0,1,1),(1,0,0,0,1,0)})
v=audit(I)
p=(6,6,7,7,8,8,8,8)
assert len(I)==20 and sum(v)==sum(p)-20==38
a=max(sum(map(min,v,w)) for w in permutations(p[:6]))
assert a==35
print("PASS six variables at size 20, raw = 38 and best with these six caps =",a)
# Unrestricted choice of five high directions can attain the budget
# for an actual binary ideal, without the six-slope constraint.
p=(5,6,6,7,8,8,10,10)
v=sorted(audit(initial(20)))
assert v==[4,8,8,10,10] and sum(map(min,v,p[3:]))==sum(p)-20==40
assert sum(map(min,v,p[1:6]))<40
print("REJECT using freely selected high ranks. A genuine five-variable ideal has capped sum 40.")
# A parity trap when the tangent center is odd.
assert 5**2 < 10*5-24
assert all(max(0,b)**2>=12*b-35 for b in range(-17,18,2))
print("REJECT 10 b - 24 at b=5. PASS 12 b - 35 for odd b with |b| <= 17.")
