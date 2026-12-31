#!/usr/bin/env python3
"""Exact controls for the differential incidence argument, Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
if not __debug__: raise RuntimeError("omit -O")
def rank(rows):
    basis={}
    for x in rows:
        y=list(map(Q,x))
        for i in sorted(basis):
            y=[v-y[i]*b for v,b in zip(y,basis[i])]
        if any(y):
            i=next(k for k,z in enumerate(y) if z)
            basis[i]=[v/y[i] for v in y]
    return len(basis)
def incidence(pts):
    x,y=zip(*pts)
    assert len(set(x))==len(pts)==8
    T=[]; L=[];BL=[]
    for i,j,k in combinations(range(8),3):
        v=[0]*8
        v[i],v[j],v[k]=x[j]-x[k],x[k]-x[i],x[i]-x[j]
        if sum(a*b for a,b in zip(v,y))==0:
            T.append((i,j,k))
            L.append(v)
            m=Q(y[i]-y[j],x[i]-x[j])
            BL.append([m*c for c in v])
    assert all(len(set(a)&set(b))<=1 for a,b in combinations(T,2))
    l=rank(L)
    j=rank([u+v for u,v in zip(L,BL)])
    print('triples',T,'chambers',58-2*len(T),'ranks of L and [L,BL]',l,j)
    return len(T),l,j
dep=[(0,0),(2,0),(4,0),(5,1),(6,1),(7,1),(10,2),(12,2)]
a,l,j=incidence(dep)
assert (a,l)==(7,5) and j>l
print('REJECT extending the independent-abscissa bound to distinct rational values.')
p=[(0,0),(1,0),(2,1)]
for x,(a,b) in zip([4,7,13,22,41],[(0,1),(1,2),(2,0),(3,4),(3,5)]):
    u,v=p[a];w,z=p[b]
    p.append((x,v+Q((z-v)*(x-u),w-u)))
assert incidence(p)==(5,5,5)
print('PASS five triples at distinct abscissae with no extra incidences.')
