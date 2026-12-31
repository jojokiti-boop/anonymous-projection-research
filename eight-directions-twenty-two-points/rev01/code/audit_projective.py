"""Optional independent symbolic check using SymPy 1.14.0."""
if not __debug__: raise SystemExit("omit -O")
import sympy as s
from itertools import permutations, combinations, product
from collections import defaultdict,Counter
from functools import cache
a,b,d,g=s.Matrix([1,0,0]),s.Matrix([0,1,0]),s.Matrix([0,0,1]),s.Matrix([1,1,1])
c,e,f=-a-b,a+d,b+d
v=[a,b,c,d,e,f,g]
t=s.Symbol('t')
h=c+t*e
print('B coordinates in the diagonal frame')
print(s.Matrix.hstack(c,e,f).inv()*s.Matrix.hstack(a,b,d,g))
def form(q):
 T=s.Matrix.hstack(c,e,f)
 y=T*q*T.inv()
 for u in v:assert any((y*u).cross(w).is_zero_matrix for w in v)
 print(y,s.factor(-(y*h)[2]/(y*h)[1]))
form(s.diag(1,-1,1)); form(s.Matrix([[0,1,0],[1,0,0],[0,0,1]]))
def meet(i,j,k,l):
 return i.cross(j).cross(k.cross(l))
eD=a+t*d
cD=meet(a,b,eD,g)
hD=meet(b,eD,cD,f)
for i,j in [(eD,s.Matrix([1,0,t])),(cD,s.Matrix([1-t,-t,0])),(hD,s.Matrix([t-1,t*t,t*(t-1)]))]:
 assert i.cross(j).applyfunc(s.factor).is_zero_matrix
 print('D',i.T,j.T)
tags={'B':[(0,1)],'C':[(-s.oo,-1),(-1,0),(0,1),(1,s.oo)],'D':[(-s.oo,0),(0,1),(1,s.oo)]}
vB=v+[h]
vC=[a,b,s.Matrix([-t,-1,0]),d,e,f,g,f+t*e]
vD=[a,b,s.Matrix([1-t,-t,0]),d,eD,f,g,s.Matrix([t-1,t*t,t*(t-1)])]
N=range(8)
def mask(d):return sum(1<<k for k in d)
def sign(x):
 return 1 if x>0 else -1 if x<0 else 0
@cache
def nz(p,l,u):
 p=s.factor(p)
 if not p:return False
 roots=s.real_roots(s.Poly(p,t))
 return all(not (l<r<u) for r in roots)
def interval(case,vs,lim):
 l,u=lim
 x=u-1 if l==-s.oo else l+1 if u==s.oo else s.Rational(l+u,2)
 @cache
 def det(i,j,k):
  return s.factor(vs[i].dot(vs[j].cross(vs[k])))
 @cache
 def nd(i,j,k):
  return det(i,j,k).subs(t,x)
 for tr in combinations(N,3):
  p=det(*tr)
  assert not p or nz(p,l,u)
 flats={tuple(k for k in N if det(i,j,k)==0) for i,j in combinations(N,2)}
 assert Counter(map(len,flats))=={2:7,3:7}
 circuits=[]
 for i,j,k in combinations(N,3):
  if nd(i,j,k)==0:
   r=next(m for m in N if nd(i,j,m))
   circuits.append({i:nd(j,k,r),j:nd(k,i,r),k:nd(i,j,r)})
 for h in combinations(N,4):
  z=[(-1)**idx*nd(*(k for k in h if k!=q)) for idx,q in enumerate(h)]
  if all(z):circuits.append(dict(zip(h,z)))
 assert all(all(sum(w*vs[k][d].subs(t,x) for k,w in zz.items())==0 for d in range(3)) for zz in circuits)
 blocked=[]
 for z in circuits:
  f=mask(z); q=mask(k for k in z if z[k]<0)
  blocked.extend([(f,q),(f,q^f)])
 ch={m for m in range(256) if not any((m&f)==q for f,q in blocked)}
 assert len(ch)==44
 def edge(m,k):return m&~(1<<k),k
 eq=defaultdict(dict)
 for h in flats:
  i,j=h[:2]
  for eps in (1,-1):
   neg=mask(k for k in N if eps*nd(i,j,k)<0)
   T=[m for m in ch if m&~mask(h)==neg]
   assert len(T)==2*len(h)
   T=sorted(T)
   order=[T.pop()]
   while T:
    z=next(m for m in T if (m^order[-1]).bit_count()==1)
    order.append(z);T.remove(z)
   path=[(m,j,(1 if m>j else -1),(m^j).bit_length()-1) for m,j in zip(order,order[1:]+order[:1])]
   L=len(path)
   r=next(x for x in N if x not in h)
   for d in range(L):
    o,_,s0,k=path[d]
    w,_,s2,f=path[(d+2)%L]
    m=path[(d+1)%L][-1]
    ratio=s.factor(-s0*det(k,m,r)/(s2*det(f,m,r)))
    assert ratio.subs(t,x)>0
    eq[edge(o,k)][edge(w,f)]=ratio
    eq[edge(w,f)][edge(o,k)]=1/ratio
 assert len(eq)==70
 weights={}
 roots=0
 checks=[]
 for base in sorted(eq):
  if base in weights:continue
  weights[base]=(roots,s.Integer(1))
  todo=[base];roots+=1
  while todo:
   A=todo.pop()
   z,old=weights[A]
   for B,f in eq[A].items():
    new=s.factor(old*f)
    if B in weights:
     assert weights[B][0]==z
     gap=s.factor(new-weights[B][1])
     if gap:checks.append(s.fraction(gap)[0])
    else:
     weights[B]=z,new
     todo.append(B)
 print(case,l,u,'groups',Counter(z for z,w in weights.values()),'strict',sum(nz(p,l,u) for p in checks))
 if case!='B':
  assert any(nz(p,l,u) for p in checks)
  return
 assert not checks
 root=255-2
 Z=s.zeros(3,2)
 dist={root:Z}
 todo=[root]
 while todo:
  m=todo.pop()
  for k in N:
   o=m^(1<<k)
   if o not in ch:continue
   j,w=weights[edge(m,k)]
   new=dist[m].copy()
   new[:,j]+=(1 if m>o else -1)*w*vs[k]
   if o in dist:
    assert (dist[o]-new).applyfunc(s.factor).is_zero_matrix
   else:
    dist[o]=new
    todo.append(o)
 assert len(dist)==44
 def check(v):
  p,q=[dist[v][:,j].cross(vs[7]).applyfunc(s.factor) for j in [0,1]]
  for i in range(3):
   a,b=p[i],q[i]
   if not a and not b:continue
   if (a*b).subs(t,x)<0:continue
   if all(nz(r,l,u) for y in [a,b] if y for r in s.fraction(y)):
    return i
  raise AssertionError((v,p,q))
 cand=sorted((m for m in ch if not m>>7 and m.bit_count()%2==0),key=lambda m:[-1 if m>>j&1 else 1 for j in N])
 print('B partners',len(cand),[check(y) for y in cand])
for kind,vs in zip('BCD',(vB,vC,vD)):
 for lim in tags[kind]: interval(kind,vs,lim)
