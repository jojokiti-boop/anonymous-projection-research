#!/usr/bin/env python3
"""8D22. Standalone exact arithmetic for the bit-face proof. Python 3.10+."""
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
from math import isqrt
if not __debug__:raise RuntimeError("run with assertions enabled")
F=[sum(i.bit_count() for i in range(n)) for n in range(45)]
def W(r,s):return 22*r-Q((8*r-2*s)**2,14)
def tangent(r,s,two,u,v):
    assert u>=v>=0
    return 2*v*(8*r-2*s)+2*(u-v)*two-2*u*u-6*v*v
def positive_square(r,s,c):
    assert (r-c)%2
    assert all(max(0,b)**2>=2*c*b-c*c+1 for b in range(-r,r+1,2))
    return 2*c*(8*r-2*s)-8*(c*c-1)
P=[(r,s) for r in range(5,22) for s in range(1,r+F[r]+1) if 0<8*r-2*s and (8*r-2*s)**2<=112*r]
assert len(P)==55 and all(min(s for k,s in P if k==r)==4*r-isqrt(28*r) for r in range(5,22))
print('PASS 55 scalar rows.')
H=F[1:7]
assert H==[0,1,2,4,5,7]
assert all(H[x+y]>=H[x]+H[y] for x,y in product(range(6),repeat=2) if x+y<=5)
four=[(r,s) for r,s in P if r>=16 and s-r<=2*(s-r+10)//3+H[r-16]]
assert four==[(21,60),(21,61),(21,62)]
for r,s in four:
    need=s-r-H[r-16]; at_most=s-need-2*((need+3)//4)
    if s>60:assert at_most<r-10
    else:assert at_most==12 and tangent(r,s,2*r-2*at_most,9,5)==312>W(r,s)
print('PASS 4-face endpoint rows',four)
T=[0,0,0,1,1,2,4,4,5,7]
assert all(T[e-1]<=T[e] for e in range(1,10))
assert all(1+T[e-2]<=T[e] for e in range(3,10))
def possible(r,s):
    for m in range(6,r):
        for e in range(r-m):
            q=r-1-m-e
            if m+2*e+3*q<s-r:continue
            assert e<=4*r-15-s<=9 and q>=s-3*r+8
            if q<=T[e]:yield m,e,q
C={(r,s):list(possible(r,s)) for r,s in P if list(possible(r,s))}
assert list(C)==[(16,43),(17,47),(18,50),(19,53),(20,57),(21,60)]
print('PASS triangle candidate rows',list(C))
assert positive_square(16,43,5)==228>W(16,43)
assert positive_square(19,53,6)==272>W(19,53)
del C[16,43],C[19,53]
assert list(C.values())==[[(6,6,4)],[(6,7,4)],[(6,8,5)],[(6,9,5)]]
assert 47-6*7<17-10 and tangent(18,50,2*18-2*(50-6*7),10,4)==296>W(18,50)
for r,s in [(20,57),(21,60)]:
    low=5*r-2*(s-3*9)
    assert Q(low*low,5)>W(r,s)
print('PASS integer tangent, first-pair bounds and top-three rank exclusions.')
vertices=range(6)
edges=list(combinations(vertices,2))
triples=list(combinations(vertices,3))
def masks(vs):
    return sum(1<<edges.index(e) for e in combinations(vs,2))
M={t:masks(t) for t in triples}
assert len(M)==20 and len(edges)==15
cliques=[(set(c),masks(c)) for c in combinations(vertices,4)]
counts=Counter()
maxima=[0]*10
for G in range(1<<15):
    e=G.bit_count()
    if e>=10: continue
    tr=[t for t in triples if M[t]&G==M[t]]
    maxima[e]=max(maxima[e],len(tr))
    if e<6:continue
    q=4 if e<8 else 5
    for chosen in combinations(tr,q):
        freq=sorted(1+sum(bool(G&(1<<j)) and i in edge for j,edge in enumerate(edges))+
                    sum(i in triangle for triangle in chosen) for i in vertices)
        if q==4:
            assert freq[2]>=7 and any(m&G==m and all(set(t)<=c for t in chosen) for c,m in cliques)
        else: assert freq[-1]>=9
        counts[e,q]+=1
assert maxima==T
assert counts=={(6,4):15,(7,4):135,(8,5):180,(9,5):2220}
print('PASS 32768 labelled graphs screened. Selected triangle tests',dict(sorted(counts.items())))
