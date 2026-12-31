"""Exact small models. None is asserted to be a generic physical ambiguity."""
import itertools as it
from fractions import Fraction as F
from math import prod
if not __debug__:raise SystemExit("assertions required")
def matrix(A):return [[F(a) for a in row] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def rank(A):
 A=matrix(A);r=0
 for col in range(len(A[0])):
  k=next((i for i in range(r,len(A)) if A[i][col]),None)
  if k is None:continue
  A[k],A[r]=A[r],A[k];v=A[r][col];A[r]=[b/v for b in A[r]]
  for i in range(r+1,len(A)):
   w=A[i][col];A[i]=[x-w*y for x,y in zip(A[i],A[r])]
  r+=1
 return r
def sym(x,y):return [[F(a*d+b*c,2) for b,d in zip(x,y)] for a,c in zip(x,y)]
J=matrix([[0,0,1],[0,-2,0],[1,0,0]])
def polar(X,Y):
 a=mm(X,J);b=mm(Y,J)
 return 2*tr(mm(a,b))-tr(a)*tr(b)
e=[tuple(int(i==j) for i in range(3)) for j in range(3)]
basis=[sym(u,v) for u,v in it.combinations_with_replacement(e,2)]
G=[[polar(x,y) for x in basis] for y in basis]
assert rank(G)==6
def flat(v):return [a for row in v for a in row]
for a in (0,9):
 f=lambda x:[(x-a)*x**k for k in range(3)]
 D=lambda x,y:sym(f(x),f(y))
 marks=list(range(8))
 assert rank([flat(D(i,j)) for i,j in it.combinations(marks,2)])==6
 for i in marks:
  star=[D(i,j) for j in marks]
  assert rank(list(map(flat,star)))==(0 if i==a else 3)
  assert all(polar(x,y)==0 for x in star for y in star)
 print("PASS abstract rank-six product, totally isotropic stars, dead marks",int(a==0))
# Interpolation thresholds, degree 6. Six roots are insufficient.
p=lambda x:prod(x-i for i in range(6))
assert all(p(i)==0 for i in range(6)) and p(6)==720
print("REJECT six distinct roots as a degree-six identity")
# At a=t0 the numerator in a cancelled component vanishes even when its value is 1.
assert all(F(t-3,t-3)==1 for t in (1,2,4,5))
print("REJECT inferring zero after cancellation at a simple zero")
# Three products in a star in a nondegenerate ternary form can be isotropic if non-distinct.
def norm(u):return u[0]*u[2]-u[1]**2
rows=[[1,0,0],[0,0,1],[2,0,0]]
assert rank(rows)==2 and all(norm(x)==0 for x in rows)
assert rank([[1,j,j*j] for j in range(3)])==3
print("REJECT triangle step without distinct lines")
# A regular 58-gon model uses literal equality of cosines from opposite angles.
for k in range(1,17,2):
 def index(j):return min((2*j-k)%116,(k-2*j)%116)
 assert sorted(map(index,range(0,58,2)))==sorted(map(index,range(1,58,2)))
print("PASS eight special real directions, ordinary disjoint 29-point signs")

