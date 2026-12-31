"""Exact check of Ghiglione 2019, Table 3.2, m=12 example; not a proof of F6."""
from collections import Counter
from itertools import combinations
V=[(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(1,-3),
   (1,-2),(2,-3),(3,-2),(3,-1)]
assert all(a*d-b*c != 0 for (a,b),(c,d) in combinations(V,2))
P={(0,0):1}
for a,b in V:
    Q=Counter()
    for (x,y),c in P.items():
        Q[x,y] -= c
        Q[x+a,y+b] += c
    P={p:c for p,c in Q.items() if c}
assert Counter(P.values()) == {1:30,-1:30}
X={p for p,c in P.items() if c==1}
Y={p for p,c in P.items() if c==-1}
assert len(X)==len(Y)==30 and not X&Y
for a,b in V:
    assert Counter(b*x-a*y for x,y in X)==Counter(b*x-a*y for x,y in Y)
assert 2**11 < 60**2 <= 2**12
print('PASS: 12 pairwise independent rows; disjoint 30-point sets; 12 equal bin counts; exact ceiling 12.')
