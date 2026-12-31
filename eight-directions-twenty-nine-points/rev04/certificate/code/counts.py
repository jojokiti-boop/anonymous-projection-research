"""Count by a truncated generating series. No tuples generated. Run with -EB."""
import csv,sys,io
from pathlib import Path
from collections import Counter
from functools import lru_cache
from math import isqrt
if not __debug__:raise SystemExit("assertions required")
root=Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((root/'data/bridge.csv').read_text().splitlines()))
obs=Counter(tuple(int(x[q]) for q in ('N','d','R','S')) for x in rows)
assert len(rows)==len({tuple(x[k] for k in list(x)[:13]) for x in rows})
out=io.StringIO()
w=csv.writer(out,lineterminator='\n')
w.writerow(['N','d','R','S','coefficient_sum','bridge'])
@lru_cache(None)
def series(R,l,u,k):
 # x marks count, y rank sum, z the positive-part square contribution.
 a=[Counter() for _ in range(k+1)]
 a[0][(0,0)]=1
 for r in range(l,u+1):
  v=max(R-2*r,0)**2
  for i in range(1,k+1): # ascending implements unbounded geometric series
   for (s,t),c in a[i-1].items():
    if s+r<=3*R-6 and t+v<=29*R:a[i][s+r,t+v]+=c
 return a[k]
found=Counter()
for n in (27,28,29):
 for R in range(6,17 if n==27 else 19):
  low=R+1-n//2
  aa=max(1,(low+1)//2);bb=R//2
  P=Counter()
  # low and high outliers each have multiplicity at most one
  for a in [None,*range(1,aa)]:
   for b in [None,*range(bb+1,R)]:
    exc=[v for v in (a,b) if v is not None]
    if len(exc)==2 and not low<=a+b<=R:continue
    L=max(aa,low-a) if a else aa
    U=min(bb,R-b) if b else bb
    for (s,t),c in series(R,L,U,8-len(exc)).items():
     S=s+sum(exc);T=t+sum(max(R-2*v,0)**2 for v in exc)
     if (n-8)*T+(8*R-2*S)**2<=n*(n-8)*R:P[S]+=c
  for d in (2,3):
   cap=int(d==3 or R>=13)+int(R>=17)
   for S in range(4*R-isqrt(2*(n-8)*R),1+min(3*R-8+cap,R+sum(bin(i).count('1') for i in range(R)))):
    key=(n,d,R,S)
    if P[S]:found[key]=P[S]
    w.writerow([*key,P[S],obs[key]])
    assert P[S]==obs[key],(key,P[S],obs[key])
assert found==obs
p=root/'data/series.csv'
if sys.argv[1:]==['--emit']:p.write_bytes(out.getvalue().encode())
assert p.read_bytes()==out.getvalue().encode()
print('PASS generating series, distinct admitted keys by N,d,R,S, zero cells included')
print('nonempty cells',len(found),'keys',sum(found.values()),'polynomial products',series.cache_info().misses)

