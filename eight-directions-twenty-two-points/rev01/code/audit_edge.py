from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
from math import prod
def det(u,v,w):
 return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))
def cross(u,v):
 return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def dot(u,v):return sum(a*b for a,b in zip(u,v))
V=[(-i,1,c) for i,c in enumerate((0,0,0,10,12,15,20,30))]
N=range(8)
flats={tuple(k for k in N if det(V[i],V[j],V[k])==0) for i,j in combinations(N,2)}
assert Counter(map(len,flats))=={2:7,3:7}
print("triples",sorted(f for f in flats if len(f)==3))
circuits=[]
for h in combinations(N,3):
 i,j,k=h
 if det(V[i],V[j],V[k])==0:
  circuits.append(dict(zip(h,[k-j,i-k,j-i])))
for h in combinations(N,4):
 z=[(-1)**idx*det(*(V[k] for k in h if k!=q)) for idx,q in enumerate(h)]
 if all(z):circuits.append(dict(zip(h,z)))
assert all(all(sum(w*V[k][d] for k,w in zz.items())==0 for d in range(3)) for zz in circuits)
def mask(d):return sum(1<<k for k in d)
blocked=[]
for z in circuits:
 f=mask(z); q=mask(k for k in z if z[k]<0)
 blocked.extend([(f,q),(f,q^f)])
ch={m for m in range(256) if not any((m&f)==q for f,q in blocked)}
assert len(ch)==44
print(Counter((m.bit_count()%2,sum((m^1<<k) in ch for k in N)) for m in ch))
def edge(m,k):return m&~(1<<k),k
X=[('367',0,'045',-1),('3567',4,'34',-1),('567',4,'247',+1),('56',2,'256',+1),('',6,'67',+1),('7',6,'036',-1)]
def Xedge(i):
 a,b,h,f=X[i]
 return mask(map(int,a)),b
ratios=[]
for i,(_,_,h,eps) in enumerate(X):
 A,k=Xedge(i)
 B,l=Xedge((i+1)%6)
 h=tuple(map(int,h))
 u,v=h[:2]
 n=cross(V[u],V[v])
 assert n[2]>0
 neg=mask(j for j in N if eps*dot(n,V[j])<0)
 assert h in flats
 T=[m for m in ch if m&~mask(h)==neg]
 assert len(T)==2*len(h)
 a0,a1=A,A|1<<k
 b0,b1=B,B|1<<l
 assert all(m in T for m in (a0,a1,b0,b1))
 def steps(d):return (d&-d).bit_length()-1
 for s,t in ((a0,a1),(a1,a0)):
  for p,q in ((b0,b1),(b1,b0)):
   if (t^p).bit_count()!=1:continue
   j=steps(t^p)
   assert j in h and j not in {k,l}
   # The edge displacement is positive along v for negative-to-positive transitions.
   def orient(s,t):return (1 if s>t else -1)
   d1,d3=orient(s,t),orient(p,q)
   # determinant of (d1 lambda1 v_k + d3 lambda3 v_l, v_j) = 0.
   val=F(-d1*(j-k),d3*(j-l))
   assert val>0
   print(i,h,eps,"edges",k,j,l,"signs",d1,d3,'ratio',val)
   ratios.append(val)
   break
  else:continue
  break
assert len(ratios)==6 and prod(ratios)==9
