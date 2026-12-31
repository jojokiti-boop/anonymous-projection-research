"""Finite transcription of Tanzawa, Rev12, for testing the seed and doubling."""
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from math import factorial,prod
if not __debug__:raise RuntimeError('use assertions')
J=tuple(range(7))
def rel(p):
 return frozenset(frozenset(p[j] for j in t) for t in combinations(J,3)
                  if (t[0]+1)^(t[1]+1)^(t[2]+1)==0)
def parity(p):return (-1)**sum(p[i]>p[j] for i,j in combinations(J,2))
planes={}
for p in permutations(J):
 f=rel(p)
 assert planes.setdefault(f,parity(p))==parity(p)
assert Counter(planes.values())=={-1:15,1:15}
for f,g in combinations(planes,2):
 if planes[f]==planes[g]:assert len(f&g)==1
def switch(f,i):
 through={u for u in f if i in u}
 return frozenset(through|{frozenset(set(J)-{i}-u) for u in f if i not in u})
def coordinates(f):
 return Counter(tuple(sorted(set(J)-u)) for u in f),Counter(tuple(sorted(u)) for u in f)
def project(f,i):
 x,y=coordinates(f)
 return x+Counter(tuple(sorted(k+(i,))) for k in y)
for f in planes:
 for i in J:
  g=switch(f,i)
  assert planes[g]==-planes[f] and switch(g,i)==f and project(f,i)==project(g,i)
print('PASS parity, class intersections and 210 symbolic histogram identities')
coef=0
for f,sg in planes.items():
 for rows in combinations_with_replacement([u for u in f if 0 not in u],7):
  ex=Counter(i for u in rows for i in u)
  if tuple(ex[i] for i in J)==J:
   coef+=sg*factorial(7)//prod(factorial(x) for x in Counter(rows).values())
assert coef!=0
print('PASS alternating degree-21 coefficient of s0^0 ... s6^6',coef)
def points(s,sg):
 return [tuple(sum(c*prod(s[j] for j in u) for u,c in z.items()) for z in coordinates(f)) for f in planes if planes[f]==sg]
def hist(P,t):return Counter(x+t*y for x,y in P)
def shift(P,h):return [(x+h[0],y+h[1]) for x,y in P]
for s in [J,(-9,-3,0,1,4,8,22),(3,6,12,18,21,25,34)]:
 A,B=points(s,1),points(s,-1)
 assert len(set(A))==len(set(B))==15 and set(A)!=set(B)
 assert sum(y**7 for x,y in A)-sum(y**7 for x,y in B)==coef*prod(s[j]-s[i] for i,j in combinations(J,2))
 for v in [s[0],17]:
  step=1+max(y for x,y in A+B)-min(y for x,y in A+B)
  h=(-v*step,step)
  L,R=A+shift(B,h),B+shift(A,h)
  assert len(set(L))==len(set(R))==30 and set(L)!=set(R)
  assert all(hist(L,a)==hist(R,a) for a in (*s,v))
print('PASS 6 actual 30-site pairs including repeated observation, integer arithmetic')
assert len(set(points([0]*7,1)))==1
print('REJECT using seven identical parameters directly without projective completion')

