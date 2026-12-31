#!/usr/bin/env python3
"""Exact obstruction for a special real arrangement with seven triple lines.
Independent of the generic result. No imports from other checkers.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod

if not __debug__:
    raise SystemExit("omit -O")
x = tuple(range(8))
c = (0, 0, 0, 10, 12, 15, 20, 30)
V = frozenset(x)


def slope(i, j):
    return Q(c[i]-c[j], x[i]-x[j])


def chambers():
    slopes = sorted({slope(i, j) for i, j in combinations(V, 2)})
    samples = [slopes[0]-1] + [(a+b)/2 for a,b in zip(slopes, slopes[1:])] + [slopes[-1]+1]
    T = set()
    for a in samples:
        order = sorted(V, key=lambda i: c[i]-a*x[i])
        for j in range(9):
            q = frozenset(order[:j])
            T.update((q, V - q))
    assert len(T) == 44
    count = Counter((len(t)%2, sum((t ^ {i}) in T for i in V)) for t in T)
    assert count == {(0,3):18, (1,3):18, (0,4):4, (1,4):4}
    print("PASS 44 chambers. Each parity has 18 triangular and 4 quadrilateral chambers.")
    return T


def boundary(H, sign, T):
    i,j = H[:2]
    a = slope(i,j)
    y = [sign*(c[k]-c[i]-a*(x[k]-x[i])) for k in x]
    assert tuple(k for k in x if y[k]==0) == H
    t = frozenset(k for k in x if y[k] < 0)
    start = t
    E = []
    for k in H+H:
        assert t in T
        E.append((t-{k},k))
        t = t ^ {k}
    assert t == start and len(set(E)) == len(E)
    return E


def coefficient(H, k):
    i,j = sorted(set(H)-{k})
    return abs(x[i]-x[j])


def certificate(T):
    data = [
        ('367',0,'045',-1),
        ('3567',4,'34',-1),
        ('567',4,'247',1),
        ('56',2,'256',1),
        ('',6,'67',1),
        ('7',6,'036',-1)]
    edges = [(frozenset(map(int,A)),i) for A,i,_,_ in data]
    ratios = []
    for t,(_,_,line,sign) in enumerate(data):
        H = tuple(map(int,line))
        E = boundary(H,sign,T)
        u = edges[t]
        v = edges[(t+1)%len(edges)]
        assert (E.index(u)-E.index(v))%len(E) in (2,len(E)-2)
        if len(H)==2:
            assert u[1]==v[1]
            ratio=Q(1)
        else:
            ratio=Q(coefficient(H,v[1]),coefficient(H,u[1]))
        ratios.append(ratio)
    assert ratios==[5,1,Q(3,5),3,1,1] and prod(ratios)==9
    print("PASS six boundary ratios",*ratios,"product",prod(ratios))
    print("REJECT equality at 44 sites for this special arrangement. The product would have to be 1.")


if __name__ == '__main__':
    certificate(chambers())
