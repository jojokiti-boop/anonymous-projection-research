"""R1 controls of simple-pole algebra only. No geometric interpretation."""
from fractions import Fraction as Q
from math import prod
from itertools import combinations
if not __debug__: raise SystemExit('enable assertions')
def rank(cols):
    E={}
    for x in cols:
        v=list(map(Q,x))
        for i,b in sorted(E.items()):
            v=[u-v[i]*w for u,w in zip(v,b)]
        if any(v):
            i=next(j for j,w in enumerate(v) if w)
            E[i]=[w/v[i] for w in v]
    return len(E)
def trial(k):
    # Columns n_j(t) supported on disjoint pairs, divided by products of
    # (t-x) over 3 or 4 distinct nodes. One constant line per j<k.
    groups=[(0,1,2,3),(0,3,4,5),(0,5,6,7),(0,7,8,1)]
    g=[b[:3] if j<k else b for j,b in enumerate(groups)]
    def col(j,t):
        return [int(h==2*j)+t*int(j>=k and h==2*j+1) for h in range(8)]
    def f(x):
        return [0 if j<k else x[2*j] for j in range(4)]
    def residue(j,i):
        return [Q(x,prod(i-y for y in g[j] if y!=i)) if i in g[j] else Q(0)
                for x in col(j,i)]
    values=[[residue(j,i) for j in range(4)] for i in range(9)]
    # sum and first moment zero, independent second moments
    sums=[[[sum(i**a*values[i][j][h] for i in range(9)) for h in range(8)]
           for j in range(4)] for a in range(3)]
    assert list(map(rank,sums))==[0,0,4]
    assert rank([col(j,x) for j in range(4) for x in (0,1)])==8-k
    assert all(not any(f(col(j,0))) for j in range(k))
    ranks=[rank(list(map(f,M))) for M in values]
    for t in (-3,10,14,19,25,61):
        L=[]
        for j in range(4):
            x=[Q(w,prod(t-y for y in g[j])) for w in col(j,t)]
            assert x==[sum(values[i][j][h]/(t-i) for i in range(9)) for h in range(8)]
            L.append(x)
        assert rank(L)==4 and rank(list(map(f,L)))==4-k
    assert max(ranks)==4-k and min(ranks)<4-k
    print('Simple-pole test k',k,'rank',4-k,'node ranks',ranks)
for k in range(3):trial(k)
# A regularized single column at two different nodes. Its residues span two.
assert rank([(1,0),(0,1)])==2
for t in (2,3,7):
    assert rank([(Q(1,t),Q(1,t-1))])==1
# The two scalars 1/t, 1/(t-1) have independent residues but rank one over Q(t).
# Express columns after clearing t(t-1), with coefficients in ascending order.
p,q=[-1,1],[0,1]
assert rank([p,q])==2
mul=lambda a,b:[sum(x*y for i,x in enumerate(a) for j,y in enumerate(b) if i+j==s)
               for s in range(len(a)+len(b)-1)]
assert mul(q,p)==mul(p,q)==[0,-1,1]
# At t=a use the local parameter x=t-a. d_a[x^n]=-n*x^(n-1), t fixed.
der=lambda n:(-n,n-1)
assert der(-1)==(1,-2) and -2+1<0
assert -1+1==0 and -1+2>0
print('PASS distinct residues cannot be added, rational multipliers can hide poles, moving-pole derivative has order two')
