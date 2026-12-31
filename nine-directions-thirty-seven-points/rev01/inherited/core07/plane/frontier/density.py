"""Finite premises for the new ordinary proof. No realizability assumption."""
from pathlib import Path
import json
from fractions import Fraction as F
from itertools import combinations
root=Path(__file__).resolve().parent
data=json.loads((root/'remaining.json').read_text())
profiles=json.loads((root/'raw.json').read_text())['survivors']
def need(v):
 if not v:raise ValueError('inconsistent finite premise')
def check(row):
 r,R,S,a=row
 need(len(a)==9 and sum(a)==S==3*R-9)
 e=R-1-(9-r)
 ps=[j for tag,T,B,w,j,y in profiles if (2 if tag==2 else 3,T,B,w)==(r,R,S,a)]
 need(ps and 0<e<=3)
 for q,d,f,t,k,b in ps:
  need(f==t==k==0 and q+d+1==R and q in [9-r,10-r])
  if q==10-r:need(b==0 and r==3)
 if e==3:need(max(a)==3 and (a.count(3)<=4 or R==11))
 for u in range(1,R+1):
  if 4*min(u+sum(j.bit_count() for j in range(u)),2*u-1+e)>=9*u:
   need((u in [7,8]) and e==3 and (9*u+3)//4==2*u+2)
 T=9*R-2*S;c=F(T,243);E=R-T*c
 L=36*(F(R,36)-3*c/4)*(F(R,36)+c/4)
 gap=(L-E)**2-36*c*c*E
 need(E>0 and L>E and (gap>0)==(R>9))
 print('tag',r,R,''.join(map(str,a)),'e',e,'L',L,'E',E,'squared gap',gap)
 return gap<0
kept=[row for row in data if check(row)]
need(len(data)==14 and len(kept)==8)
graphs=[]
for edges in combinations(combinations(range(4),2),3):
 deg=[sum(i in e for e in edges) for i in range(4)]
 if all(a<=b for a,b in zip(deg,[1,1,2,2])):
  need(deg==[1,1,2,2] and (2,3) in edges and (0,1) not in edges)
  graphs.append(edges)
need(len(graphs)==2)
for row in (data[0],data[-1]):
 try:check([*row[:3],row[3][:-1]])
 except ValueError:pass
 else:raise AssertionError('malformed input')
print('PASS two paths, two malformed controls rejected, 14 -> 8 assuming ordinary arguments')
def inverse(a):
 l=[9-2*i for i in a]
 return sum(F(t*t,36) for t in l)+F(sum(l)**2,972)
def equal(a):
 need(inverse(a)<=9)
 if inverse(a)<9:return False
 weights=[F(9-2*i,36)+F(45,972) for i in a]
 row=[108*(w-sum(weights)/36) for w in weights+[0]*27]
 need(row==[21]*2+[15]*6+[3]+[-5]*27)
 need(sum(x*x for x in row)==108**2//4)
 p=lambda t:(t-15)*(t+5)
 need(p(27)**2>sum(p(t)**2 for t in row))
 print('full projection equality excluded',p(27)**2,sum(p(t)**2 for t in row))
 return True
out=[row for row in kept if not equal(row[-1])]
need(len(out)==6)
print('PASS six tagged cases after the vector test',out)
