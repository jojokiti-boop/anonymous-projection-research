"""T3. Exact arithmetic for a formal failure and for the sharp guards."""
from itertools import combinations
from fractions import Fraction as Q
from math import prod
from collections import Counter
from pathlib import Path
import csv
if not __debug__: raise SystemExit('enable assertions')

def rank(cols):
    base={}
    for v in cols:
        v=list(map(Q,v))
        for i,w in sorted(base.items()):
            v=[a-v[i]*b for a,b in zip(v,w)]
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            base[j]=[x/v[j] for x in v]
    return len(base)
def counter(pencil):
    # z=1,...,9. Only test the stacked equations, never a component.
    z=range(1,10)
    C=[0 if pencil and t<=5 else t**3 for t in z]
    cols=[(1,t,t*t,c,t*c) for t,c in zip(z,C)]
    assert max(sum(1 for a in z if rank([cols[k-1][:2]+cols[k-1][3:4] for k in [i,j,a]])==2)
               for i,j in combinations(z,2)) == (5 if pencil else 2)
    assert all(rank(B)==5 for B in combinations(cols,7))
    # On six ordinary columns or on five columns in a pencil use
    # Vandermonde null vectors on two shifted supports.
    n=4 if pencil else 6
    def bary(T):
        return [Q(1,prod(x-y for y in T if y!=x)) if x in T else Q(0) for x in z]
    u,v=[bary(range(b,b+n)) for b in (1,2)]
    A=[[x*y-w*t for x,w in zip(u,v)] for t,y in zip(u,v)]
    assert rank(A)==2
    assert all(A[i][j]+A[j][i]==0 for i in range(9) for j in range(9))
    assert all(sum(x*c[k] for x,c in zip(row,cols))==0 for k in range(5) for row in A)
    # H=A*delta is a nonzero polynomial in the stacked kernel with delta.H=0.
    zeros=[i for i,row in enumerate(A) if not any(row)]
    assert len(zeros)==(4 if pencil else 2)
    killed=zeros[-3:]
    rho=4-((9-len(killed))-rank([v for i,v in enumerate(cols) if i not in killed]))
    assert rho==2
    assert all(4-(4-rank(B))>=3 for B in combinations(cols,4))
    print('Formal skew, pencil cap',5 if pencil else 2,'zeros tested (one-based)',
          [i+1 for i in killed],'coordinate rank',rho,'nonzero skew rank',rank(A))
def budget():
    out=Counter(); guard=[]
    with (Path(__file__).resolve().parents[1]/'data/readings5157.csv').open() as f:
        for y in csv.DictReader(f):
            if y['r']!='3':continue
            a=list(map(int,y['ranks'].split()))
            S,R=int(y['S']),int(y['R'])
            J=sum(a[i] for i in (0,1,4))
            d=S-2*R+1
            assert 2*(3*R-6-S)==3*(J-3-d)+S-3*J
            assert S-3*J==sum((b-c)*u for c,b,u in zip(a,a[1:],(2,4,3,2,4,3,2,1)))
            if S>3*R-6 or (S==3*R-6 and len(set(a))!=1):
                assert d>J-3 and y['rule']=='K-three'
                out['above' if S>3*R-6 else 'unequal']+=1
            elif S==3*R-6:
                assert y['rule']=='K-skew' and d==J-3
                guard.append(int(y['raw0']))
    assert out=={'above':206,'unequal':109} and guard==[4648,4902,4903,4904]
    print('T3 within existing K-three',dict(out),'uniform boundary retained on K-skew',guard)
if __name__=='__main__':
    counter(False);counter(True);budget()
    print('PASS arithmetic and formal controls only')
