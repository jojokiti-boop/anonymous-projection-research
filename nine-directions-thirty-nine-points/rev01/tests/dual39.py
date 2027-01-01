"""Exact rank controls for Section 10. No geometric realizability claim."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod
from pathlib import Path
import json

if not __debug__: raise SystemExit('Enable assertions')

def kernel(cols):
    # Carry one coordinate vector per input column, recording all relations.
    pivots={}
    for j,col in enumerate(cols):
        x=list(map(Q,col))
        y=[Q(int(k==j)) for k in range(len(cols))]
        for i,(u,v) in pivots.items():
            if x[i]:
                y=[a-x[i]*b for a,b in zip(y,v)]
                x=[a-x[i]*b for a,b in zip(x,u)]
        if any(x):
            i=next(i for i,t in enumerate(x) if t)
            pivots[i]=([a/x[i] for a in x],[a/x[i] for a in y])
        else:
            assert not any(combine(cols,y))
            yield y

def combine(cols,v):
    return [sum(x*y for x,y in zip(row,v)) for row in zip(*cols)]

def rank(cols):
    return len(cols)-len(list(kernel(cols)))

def model(bad):
    # W is the first ten coordinates. The last two are the physical ones.
    z=tuple(range(9))
    groups=[(0,1,2,3),(4,5,6,7),(0,1,4,5),(2,3,6,8)]
    if bad:
        groups[0]+=(7,)
        groups[1]=groups[1][:-1]
    def vec(a):return [a.get(k,0) for k in range(12)]
    W=[[vec({2*j:1,2*j+1:x}) for j,p in enumerate(groups) if i in p]
       +([vec({i+1:1})] if i>=7 else []) for i,x in enumerate(z)]
    c=[[((i+1)**k+17*k+7*i)%101 for k in range(1,11)]+[-x,1] for i,x in enumerate(z)]
    A=[B+[v] for B,v in zip(W,c)]
    assert all(len(B)==3 and all(v[-2]+x*v[-1]==0 for v in B) for B,x in zip(A,z))
    assert all(rank(B+D)==6 for B,D in combinations(A,2))
    def cols(b,arr):return [[n*x**r for r in range(b+1) for n in v] for B,x in zip(arr,z) for v in B]
    assert [rank(cols(j,W)) for j in range(3)]==[10,14,18-bad]
    ranks=[rank(cols(j,A)) for j in range(3)]
    assert ranks==[12,23,27-bad]
    S=list(kernel(cols(1,A)))
    assert len(S)==4 and all(not any(v[2::3]) for v in S)
    ZS=[[x*y for x in z for y in v[3*x:3*x+3]] for v in S]
    assert all(not any(combine(cols(0,A),v)) for v in S+ZS)
    joint=rank(S+ZS)
    assert joint==8-bad
    V=[[combine(block,v[3*i:3*i+3]) for v in S] for i,block in enumerate(A)]
    D=sum(V,[])
    m=rank(D)
    intersections=[m+3-rank(D+block) for block in A]
    if not bad:
        assert [rank(B) for B in V]==intersections
        assert m==8 and sum(intersections)==m+8
    else:
        assert sum(intersections)<m+8
    print('ranks at degrees 0/1/2',ranks,'joint rank',joint,'m',m,'load',sum(intersections))

def budgets():
    pop=lambda m:sum(i.bit_count() for i in range(m))
    assert (27-(24-1),27-(36-9))==(4,0)
    assert (27-9)-(12-2)==8
    assert pop(6)==7 and min(i for i in range(11) if pop(i)>=8)==7
    for m in range(11):
        if m+8<=m+pop(m):assert m>=7 and m+8>=15
    assert [6+6*k+(6-k)*2 for k in range(2)]==[18,22] and 22<3*2*4
    assert [(h,k) for h in range(3,5) for k in range(5) if h<=4-k]==[(3,0),(3,1),(4,0)]
    # Every nonconstant generator costs >=1, so k<=1 forces a common factor.
    for k in [0,1]:
        for term in combinations_with_replacement(range(4),3):
            if sum(i>=k for i in term)<=2: assert k==1 and 0 in term
    for h in range(1,5):
        for d in range(h+1):
            for n in (8,9):
                rr=[t for t in combinations_with_replacement(range(h+1),n) if n*h-sum(t)<=2*h-2*d]
                hits=min(sum(i>0 for i in t) for t in rr)
                need=min(sum((i+1)//2 for i in t) for t in rr)
                if h<=2:assert hits>2*(h+d)-1
                if h==3:assert need>(h+d)+pop(h+d)
                if h==4:assert need+(9-n) > 4+d+8
    print('PASS load >=15, 24>22, constant rank and fixed-factor budgets')

def vandermonde():
    # A weighted skew matrix sharp for two or three relations.
    # These are abstract matrices only.
    z=(-11,-7,-3,0,4,8,12,19,21)
    for d in (2,3):
        n=0
        for x in combinations(z,d+2):
            w=[Q(1,prod(a-b for b in x if b!=a)) for a in x]
            mat=[[(b-a)*u*v for b,v in zip(x,w)] for a,u in zip(x,w)]
            for i,row in enumerate(mat):
                assert all(row[j]==-mat[j][i] for j in range(len(x)))
                assert sum(bool(r) for r in row)==d+1
                assert all(sum(r*b**p for r,b in zip(row,x))==0 for p in range(d))
                assert sum(r*b**d for r,b in zip(row,x))!=0
            n+=1
        print('Vandermonde moments',d,'sharp matrices',n,'support',d+2)

if __name__=='__main__':
    model(0)
    model(1)
    budgets()
    vandermonde()
