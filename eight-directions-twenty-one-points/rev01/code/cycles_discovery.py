#!/usr/bin/env python3
"""Optional historical route to the rational negative control in cycles.py.

Run with a single BLAS thread and NumPy. The printed candidate is exploratory.
Neither the numerical singular vectors nor convergence are trusted. All data
required for exact independent verification are hard-coded in cycles.py,
which needs only standard Python. Different BLAS choices may change the search.
The first seed provided the reported rational certificate.
"""
import numpy as n,math,random,sys
random.seed(4383)
def go(seed,steps=5000):
 p=[2]*9+[3]; k=len(p); I=n.eye(21); M=n.zeros((21,21)); C=n.zeros((21,k)); j=0; dirs=[]
 for i,s in enumerate(p):
  C[j:j+s,i]=1/math.sqrt(s)
  for v in range(s):M[j+v,j+v]=1; M[j+v,j+(v+1)%s]=1
  j+=s
 D=C@C.T
 E=n.linalg.eigh(I-D)[1][:,k:]
 for i in range(6):
  while True:
   q=random.sample(range(21),21)
   if not M[n.arange(21),q].sum():break
  M[n.arange(21),q]=1
 r,c=n.nonzero(M)
 def scores(M,full=False):
  h=C.T@M@C
  m=E.T@M@E
  a=n.linalg.svd(m,compute_uv=False)
  low=n.linalg.eigvalsh(h+h.T)[0]/2
  return a.sum()+n.trace(h)-low
 score=scores(M)
 maxscore=score;bestM=M.copy()
 for it in range(steps):
  T=1.5*(1-it/steps)**4+.005
  ia,ib=random.sample(range(len(r)),2)
  a,b=r[ia],r[ib]; x,y=c[ia],c[ib]
  if (a//2==x//2 or b//2==y//2 or a>=18 and x>=18 and (x-a)%3<2 or b>=18 and y>=18 and (y-b)%3<2): continue
  if M[a,y] or M[b,x]: continue
  M[a,x]=M[b,y]=0;M[a,y]=M[b,x]=1
  v=scores(M)
  if v>=score or v>=score+T*math.log(random.random()):
   score=v;c[ia],c[ib]=y,x
   if score>maxscore:
    maxscore=score;bestM=M.copy()
  else:M[a,x]=M[b,y]=1;M[a,y]=M[b,x]=0
 return bestM
M=go(0,110000)
C=n.zeros((21,10)); J=n.ones(21)
for j in range(9): C[2*j:2*j+2,j]=1
C[-3:,-1]=1
D=C / n.linalg.norm(C,axis=0)
F=n.eye(21)[::2].T[:,:10]-n.eye(21)[1::2].T;F=n.column_stack([F,n.array([0]*18+[1,1,-2])])
E=F/n.linalg.norm(F,axis=0)
X=D.T@M@D
q=n.linalg.eigh(X+X.T)[1][:,0]
a=D@q
a=n.rint(a*1000).astype(int)
a=21*a-a.sum()*n.ones(21,dtype=int)
print("a =",a.tolist()[::2][:9]+[a[-1].item()])
h=E.T@M@E;u,s,v=n.linalg.svd(h);V=u@v
print('opt',s.sum()+n.trace(X)-a@M@a/(a@a))
Q=n.eye(11)
normals=[]
for j in range(10):
 x=V[:,j]
 y=x.copy()
 y[j]+=1 if x[j]>=0 else -1
 p=n.eye(11)-2*n.outer(y,y)/(y@y)
 V=p@V;Q=Q@p
 z=n.rint(200*y/n.linalg.norm(F,axis=0)).astype(int)
 normals.append(list(map(int,z)))
for j in range(11):
 if V[j,j]<0:
  z=n.eye(11,dtype=int)[:,j];normals.append(list(map(int,z)))
U=n.eye(21)
for z in normals:
 w=F@z
 U=U@(n.eye(21)-2*n.outer(w,w)/(w@w))
print('cert',((U-n.outer(a,a)/(a@a))*M).sum(),n.linalg.norm(U@a-a))
print('normals =',normals)
P=n.arange(21); W=n.array([j^1 for j in range(18)]+[19,20,18]);A=M.copy()
A[P,P]=0;A[P,W]=0
assert A.sum()==126
perms=[P.tolist(),W.tolist()]
def aug(i,mark):
 for j in n.where(A[i]>0)[0]:
  if j in mark:continue
  mark.add(j)
  if j not in match or aug(match[j],mark):
   match[j]=i
   return True
 return False
for _ in range(6):
 match={}
 for i in range(21):assert aug(i,set())
 y=n.empty(21,dtype=int)
 for j,i in match.items():y[i]=j
 A[P,y]=0
 perms.append(y.tolist())
print('perms =',perms)
assert A.sum()==0

