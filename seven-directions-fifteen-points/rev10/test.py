from itertools import permutations,combinations
from math import prod
from collections import Counter
from pathlib import Path
I=range(7)
def lines(s):return frozenset(frozenset(map(int,t))for t in s.split())
F=lines('012 034 056 135 146 236 245')
G=lines('013 025 046 126 145 234 356')
def act(p):return frozenset(frozenset(p[i]for i in t)for t in F)
D={}
for p in permutations(I):
 r=sum(i>j for i,j in combinations(p,2))%2
 assert D.setdefault(act(p),r)==r
assert act([0,1,3,2,5,6,4])==G and D[G]==1
P=[[f for f in D if D[f]==r]for r in range(2)]
assert all(len(A)==15 and all(len(f&g)==1 for f,g in combinations(A,2)) for A in P)
def mask(f):return sum(1<<j for j,t in enumerate(combinations(I,3)) if frozenset(t) in f)
for A in P:print(list(map(mask,A)))
for s in [list(range(-3,4)),[0,-15,-6,3,6,15,1]]:
 def pt(f):return tuple(sum(prod(s[i]for i in I if (i in t)==r)for t in f)for r in [False,True])
 A,B=[sorted(map(pt,L))for L in P]
 print(s,A,B,set(A)&set(B))
 assert len(set(A))==len(set(B))==15
 for t in s:
  def hist(V):return sorted(x+t*y for x,y in V)
  assert hist(A)==hist(B)
  print(t,hist(A))
 assert hist(A[:-1])!=hist(B) and Counter(x+100*y for x,y in A)!=Counter(x+100*y for x,y in B)
 v=sum(y**7 for x,y in A)-sum(y**7 for x,y in B)
 print(v,v//prod(j-i for i,j in combinations(s,2)))
 if s[0]==0:assert pt(F)==pt(G)==(3240,-1323) and len(set(A)&set(B))==1
 else:assert not set(A)&set(B) and sorted((x,-y)for x,y in A)==B
