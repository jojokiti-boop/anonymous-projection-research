"""Section 10, span defect. Standalone exact rational controls of one linear step.
Adapted from the four groups of D39 tests/dual39.py. Indices start at 0.
No assertion of independent slopes, actual matchings or derivative identities.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

if not __debug__:
    raise SystemExit("Enable assertions")

def rank(vectors):
    echelon = {}
    for vec in vectors:
        x = list(map(Q, vec))
        for j, row in sorted(echelon.items()):
            if x[j]:
                x = [a-x[j]*b for a,b in zip(x,row)]
        if any(x):
            j = next(i for i,a in enumerate(x) if a)
            echelon[j] = [a/x[j] for a in x]
    return len(echelon)

def unit(j):
    return [int(k == j) for k in range(12)]

def add(*vectors):
    return [sum(col) for col in zip(*vectors)]

def scale(x,v):
    return [x*y for y in v]

def experiment(site, mode):
    z = range(9)
    groups = [(0,1,2,3),(4,5,6,7),(0,1,4,5),(2,3,6,8)]
    # W = span(e0,...,e9). One line over each incident group.
    vec = lambda i,g: add(unit(2*g),scale(i,unit(2*g+1)))
    V = [[vec(i,g) for g,t in enumerate(groups) if i in t] for i in z]
    W = [v[:] for v in V]
    p = unit(1 if site == 6 else 2)
    W[7].append(unit(8))
    W[site].append([unit(9),add(unit(8),p),p][mode])
    A = [B+[[((i+1)**k+17*k+7*i)%101 for k in range(1,11)]+[-i,1]]
         for i,B in enumerate(W)]
    word = ''.join(map(str,sorted(map(len,A))))
    assert word == ('233333334' if site==6 else '333333333')
    assert all(rank(a+b)==len(a+b) for a,b in combinations(A,2))
    assert all(v[10]+i*v[11]==0 for i in z for v in A[i])
    assert all(rank([v[10:] for v in a])==1 for a in A)

    def ev(b):
        return [sum([scale(i**j,v) for j in range(b+1)],[])
                for i in z for v in A[i]]
    r = [rank(ev(b)) for b in range(3)]
    assert r == [12,23,27]
    # The explicit stresses annihilate powers through 1 by cubic interpolation.
    S = []
    for g,t in enumerate(groups):
        v = [scale(Q(1,prod(i-j for j in t if j!=i)),vec(i,g))
             if i in t else [0]*12 for i in z]
        assert all(rank(A[i]+[v[i]])==len(A[i]) for i in z)
        assert not any(add(*v)) and not any(add(*(scale(i,v[i]) for i in z)))
        S.append(v)
    flat = lambda rows: [sum(v,[]) for v in rows]
    assert rank(flat(S)) == 27-r[1] == 4
    for i in z:
        assert rank(V[i]+[v[i] for v in S])==rank([v[i] for v in S])==len(V[i])
    ZS = [[scale(i,v[i]) for i in z] for v in S]
    joint = rank(flat(S+ZS))
    assert joint == 8
    D = sum(V,[])
    m = rank(D)
    assert m == 8 and all(not any(v[8:]) for v in D)
    # Compute b(D) by the intersection formula and locate any missing entry.
    b = [m+len(a)-rank(D+a) for a in A]
    assert [b[i]-len(V[i]) for i in z] == [int(i==site and mode==2) for i in z]
    spread = rank(sum(W,[]))
    full = sum(map(len,W))-spread
    assert (spread, full, sum(b)) == [(10,8,16),(9,9,16),(9,9,17)][mode]
    assert joint <= sum(b)-m <= full
    print(word, 'site',site,'mode',mode,'ranks',r,'joint',joint,'span',spread,
          'full',full,'m',m,'b',sum(b),'b-m',sum(b)-m)

if __name__ == '__main__':
    for site in (6,8):
        for mode in range(3):
            experiment(site,mode)
    print('PASS spanning suffices, both outcomes possible after loss of span')
