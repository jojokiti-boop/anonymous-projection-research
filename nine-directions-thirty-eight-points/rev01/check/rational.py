"""A second implementation of the contraction test. No finite-field arithmetic.
Rows are sparse dictionaries using bit masks. Entries are exact rationals.
"""
from fractions import Fraction as Q
def require(x):
    if not x:raise ValueError('unexpected rank or vector')
def elim(rows):
    rows=[{i:Q(c) for i,c in w.items() if c}for w in rows]
    piv=[]
    while any(rows):
        w=min((r for r in rows if r),key=len);rows.remove(w)
        j=max(w);pivot={i:c/w[j] for i,c in w.items()}
        for v in rows:
            if j in v:
                f=v[j]
                for i,c in pivot.items():
                    v[i]=v.get(i,0)-c*f
                    if not v[i]:del v[i]
        piv.append((j,pivot))
    return piv
def check(z,d,expect):
    n=len(z)
    sets=lambda h:[u for u in range(1<<n) if u.bit_count()==h]
    rows=[]
    for u in sets(d-1):
        L=[1<<i for i in range(n) if not (u>>i)&1]
        rows.append({u|b:1 for b in L})
        rows.append({u|b:z[b.bit_length()-1] for b in L})
    E=elim(rows);r=len(E)
    print("over Q",n,d,"matrix",len(rows),len(sets(d)),"rank",r)
    require(r==expect)
    if r+1==len(sets(d)):
        j,=set(sets(d))-{i for i,w in E}
        sol={j:Q(1)}
        for i,w in reversed(E):sol[i]=-sum(c*sol[k] for k,c in w.items() if k!=i)
        require(all(sum(v*sol[i] for i,v in r.items())==0 for r in rows))
        ranks=[len(elim([{i:sol[i|j] for i in sets(h) if not (i&j)} for j in sets(d-h)]))for h in (1,2)]
        print("exact flattenings",ranks)
        require(ranks==([7,15]if d==4 else [5,5]))
z=[-8,-3,0,1,4,9,11,18,37]
for n,d,r in [(6,3,20),(7,3,34),(8,4,70),(9,4,125)]:check(z[:n],d,r)
try:check([1]*9,4,125)
except ValueError:print('PASS coincident specialization rejected')
else:raise ValueError("control escaped")
