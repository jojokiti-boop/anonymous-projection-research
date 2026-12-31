"""Separate rational contraction matrices and explicit verification of the small row conditions."""
from pathlib import Path
import json
from itertools import combinations as C
from collections import Counter
import sympy as s
H=Path(__file__).resolve().parents[1]
from generate import P
prior = json.loads((H/'inherited/core06/plane/plane.json').read_text())
for m in range(2,9):
    assert P[m] == tuple(prior[str(m)]['by_rank'][str(r)][3] for r in range(2,m+1))
assert min(prior['9']['by_rank'][str(r)][3] for r in range(4,10)) == 45
print('P11 entries for 2 through 8 match the inherited table. At 9, ranks 4 and higher start at 45.')
print('The stronger six-direction cutoff 10 for physical pencils is a separate proof input.')
for m,d in [(6,3),(7,3),(8,4)]:
    z=(2,11,29,37,43,59,71,101)[:m]
    A=list(C(range(m),d))
    B=list(C(range(m),d-1))
    def row(f,b):
        return [sum(f[i] for i in a if i not in b) if set(b)<=set(a) else 0 for a in A]
    M=s.Matrix([row(f,b) for f in [[1]*m,z] for b in B])
    N=M.nullspace()
    print(m,d,len(A)-len(N),'equations rank over Q')
    if m==7:
        v,=N
        g=dict(zip(A,v))
        D=s.Matrix([[g.get(tuple(sorted((*b,i))),0) for i in range(m)] for b in B])
        print('flattening rank',D.rank())
        assert D.rank()==5
    else:assert not N
for n in [36,37]:
    w=json.loads((H/f'certificates/rows{n}.json').read_text())['rows']
    data=json.loads((H/f'certificates/decisions{n}.json').read_text())['rules']
    assert all(u[4]==[6,2,0,0,0,0] for u in w if u[1:3]==[9,19])
    ac=Counter(a[0] for a in data)
    assert sorted(ac)==list(range(len(w)))
    assert [i for i in range(len(w)) if ac[i]>1]==([] if n==36 else [397,405,426])
    print(n,'all indices present, maximum multiplicity',max(ac.values()),'R9 S19 zero slack verified')
    for v in data:
        i,opt,rule=v[:3];r,R,S,a,_,_=w[i]
        if rule=='short cubic':assert r==2
        if rule=='repeated quadratic factor':assert max(a[:3]+a[4:7])<=4 and S<36
print('PASS')
