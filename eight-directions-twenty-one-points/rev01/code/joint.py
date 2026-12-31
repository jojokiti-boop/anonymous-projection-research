#!/usr/bin/env python3
"""Two actual partitions and one joint Gram obstruction. Entries give column per row."""
from itertools import combinations
if not __debug__:raise SystemExit("omit -O")
P = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] ,
    [1, 0, 3, 2, 5, 6, 4, 8, 9, 7, 11, 12, 10, 14, 15, 16, 13, 18, 19, 20, 17] ,
    [14, 17, 16, 8, 13, 15, 1, 20, 0, 6, 2, 7, 18, 5, 9, 4, 10, 3, 12, 11, 19] ,
    [18, 8, 1, 20, 10, 16, 15, 9, 6, 0, 7, 2, 19, 3, 17, 5, 12, 4, 13, 14, 11] ,
    [4, 6, 17, 11, 3, 10, 12, 14, 18, 20, 1, 16, 0, 15, 7, 19, 5, 13, 8, 2, 9] ,
    [5, 20, 13, 10, 6, 17, 19, 3, 2, 8, 9, 18, 15, 11, 12, 1, 14, 7, 16, 4, 0] ,
    [7, 11, 9, 13, 1, 4, 20, 5, 17, 15, 18, 0, 3, 12, 10, 2, 6, 19, 14, 8, 16] ,
    [8, 18, 10, 6, 14, 0, 7, 16, 12, 1, 19, 20, 9, 2, 13, 3, 17, 15, 11, 5, 4] ,
]
V=list(range(21))
assert len(P)==8 and all(sorted(p)==V for p in P)
assert all(len(set(r))==8 for r in zip(*P))
def blocks(p,q):
    u={a:b for a,b in zip(p,q)}
    out=[]
    while u:
        j=min(u);c=set()
        while j in u:
            c.add(j)
            j=u.pop(j)
        assert j==min(c)
        d={i for i,x in enumerate(p) if x in c}
        assert d=={i for i,x in enumerate(q) if x in c}
        out.append((c,d))
    return out
def det(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
def scalar(X):
    k=len(X); m=sum(len(c)==2 for c,d in X)
    return 3*k-m,(168-14*k+4*m)*(21-k)
X=blocks(P[0],P[1]);Y=blocks(P[2],P[3])
for x in (X,Y):
    assert sorted(len(c) for c,d in x)==[2,2,3,3,3,4,4]
    assert scalar(x)==(19,1092) and 1092>(52-19)**2
    assert all(len(c&f)==len(d&g) for (c,d),(f,g) in combinations(x,2))
print('PASS both selected pairs have scalar envelope 19 + sqrt(1092) > 52.')
print('Signs of the first four permutations',*[det(p) for p in P[:4]])
def discrepancy(X,Y):
    return [[len(c&f)-len(d&g) for f,g in Y] for c,d in X]
assert all(det(p)==1 for p in P[:4])
D=discrepancy([u for u in X if len(u[0])==2],[u for u in Y if len(u[0])==2])
assert D==[[1,0],[0,1]]
assert D[0][0]*D[1][1]!=D[0][1]*D[1][0]
print('REJECT common indicator transport at ranks 20 and 19. Cross discrepancy',D)
# Positive test at full rank. Reusing the first permutation supplies a common
# orthogonal map for all seven partitions anchored there, by construction.
star=sum((blocks(P[0],p) for p in P[1:]),[])
assert not any(map(any,discrepancy(star,star)))
print('PASS all',len(star),'parts with a common anchoring permutation.')
# Opposite signs alone can change intersections. The reflection in e0-e1
# sends every coordinate indicator to its swap. Test all singleton pairs.
U=[({i},{i}) for i in V]
W=[({i},{1-i if i<2 else i}) for i in V]
w=[1,-1]+[0]*19
assert discrepancy(U,W)==[[x*y for y in w] for x in w]
print('PASS a nonzero rank-one cross discrepancy, using reflection on two labels.')
answers=[scalar(blocks(p,q)) for p,q in combinations(P,2)]
assert len(answers)==28 and all((52-c)**2<=h for c,h in answers)
print('PASS scalar full-rank comparisons with 52 for all 28 pairs.')
