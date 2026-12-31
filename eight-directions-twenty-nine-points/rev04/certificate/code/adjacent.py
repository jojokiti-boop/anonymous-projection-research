"""Check edge chains when a minimal octagon is enlarged by a triangle."""
from four import patterns as matrices
from fourplus import templates
from collections import Counter
from itertools import combinations,product,combinations_with_replacement
def null(P,z=7,p=1009):
    n=len(P[0])
    piv={}
    for row,t in zip(P[2:],(1,z)):
        for i,k in enumerate(row):
            vec=[0]*(2*n)
            vec[P[0][i]]=1
            vec[n+P[1][i]]=t
            vec[k]=-1
            vec[n+k]=-t
            vec[0]=vec[n]=0
            for j in range(len(vec)):
                x=vec[j]%p
                if not x:continue
                if j not in piv:
                    v=pow(x,-1,p)
                    piv[j]=[(w*v)%p for w in vec]
                    break
                vec=[(w-x*y)%p for w,y in zip(vec,piv[j])]
    S=[]
    for k in range(2*n):
        if k in piv or k in (0,n):continue
        v=[0]*(2*n)
        v[k]=1
        for j in sorted(piv,reverse=True):v[j]=-sum(x*y for x,y in zip(v,piv[j]))%p
        S.append(v)
    return S
def coords(P,S):
 return [tuple(tuple(v[j] for v in S) for j in (i%6,6+(P[1][i] if i<6 else i-6))) for i in range(12)]
def dirs(A,p=1009):
 T=[]
 for i,j in product(range(12),repeat=2):
  if i==j:continue
  x,y=tuple(tuple((f-g)%p for f,g in zip(u,v)) for u,v in zip(A[i],A[j]))
  if x==y==(0,0):continue
  for k,(s,t) in enumerate([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,7),(-1,-7)]):
   if all((s*a+t*b)%p==0 for a,b in zip(x,y)):
    T.append((i,j,k,tuple((f*s if s else -g*t)%p for f,g in zip(y,x))))
 return T
order=(0,4,6,2,1,5,7,3)
def patterns(T,Y,p=1009):
 for m,B in enumerate(Y):
  d={}
  for i,j,k,v in T:
   s=B[k].denominator*pow(B[k].numerator,-1,p)
   u=tuple(x*s%p for x in v)
   d.setdefault(u,{}).setdefault(k,[]).append((i,j))
  for u,tbl in d.items():
   if len(tbl)<6:continue
   # 1..3 extra edges, 0..2 prescribed
   for C in placements:
    if sum(a%2 for a in C)==0:continue
    if any(i*2 not in C and order[i] not in tbl for i in range(8)):continue
    if any(i+8 in C for i in C if i%2==0):continue
    # no semicircuit
    if max(b-a for a,b in zip(C,(*C[1:],C[0]+16)))>8:continue
    edges=[]
    for r in range(16):
     if r in C:edges.extend([None]*C.count(r))
     elif r%2==0:edges.append(order[r//2])
    def go(q,U):
     if q==len(edges):return True
     k=edges[q]
     if k==None:return go(q+1,U)
     a=q;b=(q+1)%len(edges)
     for i,j in tbl[k]:
      if i in U and U[i]!=a or j in U and U[j]!=b:continue
      if a in U.values() and i not in U or b in U.values() and j not in U:continue
      if go(q+1,{**U,i:a,j:b}):return True
     return False
    if go(0,{}):yield m,u,C
placements=[C for C in combinations_with_replacement(range(16),3) if not any(C.count(i)>1 for i in C if i%2==0)]
if __name__=='__main__':
 if not __debug__:raise SystemExit('optimization not allowed')
 Y=templates()
 H=Counter()
 for P in matrices(6):
  S=null(P)
  if len(S)!=2:continue
  A=coords(P,S)
  assert len(set(A))==12
  T=dirs(A)
  r=list(patterns(T,Y))
  H[len(r)]+=1
 print(H)
 assert H=={0:252}
 print('PASS all triangle chain tests on 252 two-dimensional kernels.')
