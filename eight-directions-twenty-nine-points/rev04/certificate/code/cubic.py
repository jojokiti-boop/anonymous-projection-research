#!/usr/bin/env python3
"""Support test for the first nonzero signed cubic. Python 3.10+, offline.
The full-rank screen uses integer row operations in characteristic zero.
"""
from itertools import product, combinations
from math import prod, comb, gcd, isqrt
from collections import Counter
import sys

if not __debug__ or sys.argv[1:]: raise SystemExit("Run with no arguments and no -O")
CAP=28

def signatures(prefix=(),lower=1,volume=1):
    # All unordered positive exponent signatures with volume <= CAP^2.
    if sum(prefix)>2*(CAP-1):return
    if len(prefix)>=5 and sum(prefix)>=6:yield prefix
    for j in range(lower,CAP*CAP//volume):
        yield from signatures(prefix+(j,),j,volume*(j+1))

def sub(a,b):return tuple(i-j for i,j in zip(a,b))
def down(a):return set(product(*(range(i+1) for i in a)))
def vol(a):return prod(i+1 for i in a)
def both(a,b):return prod(min(i,j)+1 for i,j in zip(a,b))

def pairs(t):
    for a in sorted(down(t)):
        b=sub(t,a)
        if sum(a)<2 or (sum(a),a)>(sum(b),b):continue
        if vol(a)+vol(b)-both(a,b)>CAP:continue
        yield (a,b)
def admissible(pairs):
    masks=[down(a)|down(b) for a,b in pairs]
    def grow(offset,s,mask):
        for j in range(offset,len(masks)):
            part=mask|masks[j]
            if len(part)<=CAP:
                yield s+(j,),part
                yield from grow(j+1,s+(j,),part)
    yield from grow(0,(),set())

def column(t,a,b,indices):
    # Coefficients of A_a=A_b at the equation indexed by i.
    def entry(i,c):
        return int(i==c)-(-1)**sum(i)*prod(comb(x,y) for x,y in zip(i,c))
    return tuple(sum(entry(i,c) for c in {a,b}) for i in indices)

def rank(columns):
    basis={}
    for v in columns:
        for j,w in basis.items():
            if v[j]:
                v=[w[j]*x-v[j]*y for x,y in zip(v,w)]
                z=gcd(*v)
                if z>1:v=[x//z for x in v]
        if any(v):
            j=next(j for j,x in enumerate(v) if x)
            basis[j]=v
    return len(basis)

def checkProduct(mask):
    assert len(mask)==27
    # Leading repeated variable is represented by the last slot after sorting.
    edges=[p for p in combinations(range(4),2) if
           tuple(int(j in p) for j in range(5)) in mask]
    assert len(edges)==4 and all(sum(i in p for p in edges)==2 for i in range(4))
    assert mask=={tuple(int(j in p) for j in range(4))+(a,)
                  for p in [(),(0,),(1,),(2,),(3,),*edges] for a in range(3)}
    assert [sum(b[j]>0 for b in mask) for j in range(5)]==[9,9,9,9,18]
    # Minimal excluded monomials in these five variables.
    frontier=set()
    for v in mask:
        for i in range(5):
            u=tuple(x+int(j==i) for j,x in enumerate(v))
            if u not in mask and down(u)-{u}<=mask:frontier.add(u)
    assert len(frontier)==7 and all(sum(x>0 for x in f)<=2 for f in frontier)
    return ''.join(str(a)+str(b)+' ' for a,b in edges).strip()

def tables():
    signatures_checked=0
    counts=Counter()
    bysize=Counter()
    res=[]
    for t in signatures():
        signatures_checked+=1
        L=list(pairs(t))
        if not L:continue
        ix=sorted(down(t))
        cols=[column(t,a,b,ix) for a,b in L]
        for J,mask in admissible(L):
            counts[t]+=1
            bysize[len(mask)]+=1
            z=rank([cols[i] for i in J])
            if z<len(J):
                assert t==(1,1,1,1,2) and z==5 and len(J)==6
                res.append(checkProduct(mask))
    for t,n in sorted(counts.items(),key=lambda p:(sum(p[0]),len(p[0]),p[0])):
        print('signature',*t,'supports',n)
    print('PASS signatures before/after pair filter',signatures_checked,len(counts))
    print('PASS paired supports through size 23 and 28',sum(n for s,n in bysize.items() if s<=23),sum(counts.values()))
    assert len(res)==len(set(res))==3
    print('PASS only rank-deficient paired supports have forced size 27 and edges',sorted(res))
    print('REJECT declaring every paired support through size 28 independent.')

def residual():
    got=[]
    for r in (27,28):
        for s in range(4*r-isqrt(42*r),r+sum(i.bit_count() for i in range(r))+1):
            m=s-r-36-2*(r-27)
            if 2*m>r:continue
            d=5*r-2*(s-3*m)
            assert d>0
            g=21*d*d-5*(21*29*r-(8*r-2*s)**2)
            assert g>0
            got.append((r,s,m,g))
    assert got==[(27,75,12,7794),(27,76,13,16406),(28,78,12,3716),(28,79,13,12120),(28,80,14,21236)]
    print('PASS R S lower-r6 Gram-gap*105',got)

def controls():
    # J-I on four labels has full rank over Q. Three equations cannot suffice.
    A=[[int(i!=j) for j in range(4)] for i in range(4)]
    assert rank(A)==4 and rank(A[:3])==3
    # Degree five can survive the support screen without the exchange.
    t=(1,)*5
    coeff=[1,-1,0,0,0]
    active=[]
    for a,b in pairs(t):
        weight=sum(i*j for i,j in zip(a,coeff))
        if weight:active.append((a,b,weight))
    assert len(active)==6
    ix=sorted(down(t))
    assert all(not sum(col) for col in zip(*([w*x for x in column(t,a,b,ix)] for a,b,w in active)))
    print('PASS order-five control, paired equations alone have a nonzero vector.')
    print('PASS exchange system ranks 4 and 3 before and after dropping one equation.')
if __name__=='__main__':
    controls()
    tables()
    residual()
