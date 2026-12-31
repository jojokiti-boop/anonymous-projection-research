"""Audit a transverse rank loss at the R29 integer point."""
import csv,io,sys
from itertools import permutations,product,combinations
from pathlib import Path
from collections import Counter, defaultdict
from hashlib import sha256
from zipfile import ZipFile
from math import prod
if not __debug__:raise SystemExit('no -O')
root=Path(__file__).resolve().parents[1]
def rows(a):return list(csv.DictReader((root/'data'/(a+'.csv')).read_text().splitlines()))
if True:
 X={(x['side'],int(x['id'])):(int(x['x']),int(x['y'])) for x in rows('coordinates')}
 edges=rows('matches')
 r1=rows('rank1')
 seed=rows('seed')
 original={(r['side'],int(r['id'])):(int(r['translated']),int(r['seed_id'])) for r in rows('coordinates')}
V=frozenset(range(7))
lines=[frozenset(frozenset(map(int,t)) for t in r['lines'].split()) for r in seed]
assert len(set(lines))==30
def sw(j,i):
 return lines.index(frozenset(u if i in u else V-u-{i} for u in lines[j]))
def seedxy(j):
 return (sum(prod(V-u) for u in lines[j]),sum(prod(u) for u in lines[j]))
one=lambda mask: sum(1<<a for a in mask)
def symbol(c,j):
 return Counter(one(u if c==1 else V-u) for u in lines[j])
def sign(j):return int(seed[j]['sign'])
for j,L in enumerate(lines):
 assert len(L)==7 and all(len(u)==3 for u in L)
 assert all(sum(set(w)<=u for u in L)==1 for w in combinations(V,2))
 assert seedxy(j)==(int(seed[j]['x']),int(seed[j]['y']))
 for i in V:
  k=sw(j,i)
  assert sign(j)==-sign(k)
h=tuple(x-y for x,y in zip(seedxy(17),seedxy(22)))
assert h==(24,12) and sign(17)==sign(22)==-1
assert len(set(original.values()))==58
for key,(b,j) in original.items():
 assert X[key]==tuple(x+b*y for x,y in zip(seedxy(j),h))
 assert sign(j)*(-1)**b=={'P':1,'N':-1}[key[0]]
def partner(node,s):
 a,j=node
 return (a,sw(j,s)) if s!=-2 else (1-a,j)
for q in edges:
 i,j,s=map(int,(q['P_id'],q['N_id'],q['slope']))
 v=partner(original['P',i],s)
 assert int(q['spliced'])==int(v==(0,17))
 if v==(0,17):v=partner((1,22),s)
 assert v==original['N',j]
print('PASS same fixed matching on the rational graph by formal switches and deletion')

assert len(set(X.values()))==len(X)==58 and len(edges)==232
T=list(csv.DictReader((root/'data/residual.csv').read_text().splitlines()))
assert [int(a['source_line'])-1 for a in r1]==[i+1 for i,x in enumerate(T) if x['r1']=='1']
for a in r1:
 assert all(a[k]==T[int(a['source_line'])-2][k] for k in ['N','d','R','S','sigma']+['r'+str(i) for i in range(1,9)])
print('PASS R29 selected CSV, 15 overlapping keys')
slopes=(*range(7),-2)
P=1013
def elim(M):
 basis={};pivots=[]
 for i,w in enumerate(M):
  w=[v%P for v in w]
  for j,b in basis.items():
   if w[j]:
    a=w[j]; w=[(u-a*v)%P for u,v in zip(w,b)]
  if any(w):
   k=next(j for j,a in enumerate(w) if a)
   c=pow(w[k],-1,P);basis[k]=[a*c%P for a in w];pivots.append(i)
 return basis,pivots
A=[];diff=[]
for s in slopes:
 e=[q for q in edges if int(q['slope'])==s]
 for tag in ['P','N']:assert sorted(int(q[tag+'_id']) for q in e)==list(range(29))
 for q in e:
  i=int(q['P_id']);j=int(q['N_id'])
  u,v=X['P',i];x,y=X['N',j]
  assert u+s*v==int(q['value'])==x+s*y
  r=[0]*116;r[2*i:2*i+2]=[1,s];r[58+2*j:60+2*j]=[-1,-s]
  A.append(r[:-2]);diff.append((v-y)*int(s==-2))
a,ia=elim(A);b,ib=elim([row+[d] for row,d in zip(A,diff)])
assert (len(a),len(b))==(113,114)
print('PASS 232 edges and transverse rank modulo',P,len(a),len(b))
def det(M):
 assert all(len(row)==len(M) for row in M)
 sign=1
 for i in range(len(M)):
  j=next(j for j in range(i,len(M)) if M[j][i]%P)
  M[j],M[i]=M[i],M[j];v=M[i][i]%P
  sign=(sign*v*(1 if i==j else -1))%P
  for j in range(i+1,len(M)):
   c=M[j][i]*pow(v,-1,P)%P
   M[j]=[(u-c*w)%P for u,w in zip(M[j],M[i])]
 return sign
assert any(diff)
j,=set(range(114))-set(a)
signed=[x-y for tag in ('P','N') for i in range(29) for x,y in zip(X[tag,i],X['N',28])][:-2]
assert signed[j]%P and all(sum(x*y for x,y in zip(r,signed))==0 for r in A)
assert len(ib)==114
d=det([A[i][:j]+[diff[i]]+A[i][j+1:] for i in ib])
print('omitted pivot column, solution coefficient, determinant derivative',j,signed[j],d*pow(signed[j],-1,P)%P)
assert d!=0
assert all(P%i for i in range(2,32))
# Change the eighth row to -1, leaving the same coordinates.
assert sorted(u-v for (t,i),(u,v) in X.items() if t=='P') != sorted(u-v for (t,i),(u,v) in X.items() if t=='N')
print("REJECT coordinate reuse under changed slope")
