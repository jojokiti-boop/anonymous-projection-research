# Independent rational inequality and complete preceding band certificate test.
from fractions import Fraction as F
import csv
from pathlib import Path
def need(x):
 if not x:raise SystemExit('FAIL certificate')
rows=list(csv.DictReader((Path(__file__).parent/'firstP.tsv').open(),delimiter='\t'))
groups={}
for r in rows:
 k,n,m=map(int,(r['k'],r['n'],r['m']));x=F(r['T']);d=k-1
 need(2<=k<=10 and n>=1 and 0<x<1 and 2**m<(2*n)**k<=2**(m+1))
 P=x**d-F(d,k)*x**k-F(d,d+k)*(F(m,k)+1)*x**(d+k)
 Q=1-x-(F(m,k)+1)*x**k
 g=groups.setdefault(k,{});need(n not in g);g[n]=r['result']
 if r['result']=='success':need(P>=0 and 2**m*(1+P)**k>(2*n)**k)
 elif r['result']=='excluded':need(Q>=0 and 2**m*(1+P+Q)**k<=(2*n)**k)
 else:raise SystemExit('unknown value')
need(len(rows)==61 and set(groups)==set(range(2,11)))
for g in groups.values():
 n=max(g);need(set(g)==set(range(1,n+1)) and g[n]=='success' and all(g[j]=='excluded' for j in range(1,n)))
print('PASS 9 first successes, 52 tangent exclusions, all rational and band exact')
