"""Exact controls for the arbitrary-field product bound, independent of Lean."""
from itertools import product
from collections import Counter
from math import comb
from sympy import Matrix
if not __debug__: raise RuntimeError('assertions required')
for p,q in [(4,4),(2,4),(1,4),(2,2)]:
 n=p+q-1
 rows=list(range(n))
 def V(d):return Matrix([[a**i for i in range(d)] for a in rows])
 X,Y=V(p),V(q)
 for d,A in [(p,X),(q,Y)]:
  from itertools import combinations
  assert all(A[list(ix),:].det()!=0 for ix in combinations(rows,d))
 P=Matrix([[X[a,i]*Y[a,j] for i in range(p) for j in range(q)] for a in rows])
 assert P.rank()==n
 short=P[:-1,:]
 assert short.rank()==n-1
 # First p-1 points and remaining q-1 points are each contained in a hyperplane.
 assert X[:p-1,:].rank()<p and Y[p-1:n-1,:].rank()<q
 assert Matrix.vstack(P,P[0,:],Matrix.zeros(1,p*q)).rank()==n
 print('Q dimensions',p,q,'sharp',n,'covered truncation',n-1,'repeat and zero unchanged')
def rank2(entries):
 b={}
 for x in entries:
  while x:
   h=x.bit_length()
   if h not in b:b[h]=x;break
   x^=b[h]
 return len(b)
def dot(a,b):return (a&b).bit_count()%2
def tensor(x,y):return (x&1)*y+((x>>1)*y<<2)
pairs=list(product(range(1,4),repeat=2))
counts=Counter()
for mask in range(2**9):
 s=[e for j,e in enumerate(pairs) if (mask>>j)&1]
 h=all(any(dot(f,x) and dot(g,y) for x,y in s) for f,g in pairs)
 r=rank2(tensor(x,y) for x,y in s)
 assert not h or r>=3
 counts[(h,r)]+=1
assert counts[True,3]>0 and counts[False,2]>0 and counts[False,3]>0
print('F2 all 512 subsets of nonzero pairs, counts by (uncovered,rank)',sorted(counts.items()))
# A counterexample if the two lists are merely assumed to span.
diag=[(1,1),(2,2)]
assert all(rank2(t)==2 for t in zip(*diag)) and rank2(tensor(*t) for t in diag)==2
print('Two spanning lists alone do not force rank three.')
