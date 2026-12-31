"""Exact Bernstein certificates on L and H double-deficit profiles.
Compute by expanding both diagonal polynomials under an affine map.
Only standard-library integer and Fraction arithmetic is used.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import csv
import sys

if not __debug__:
    raise SystemExit('Run without -O')


def f_coeff(x, y, k):
    """Coefficient of X^k in f(x+yX), where 28f(v)=29v^4-2v^3+v^2."""
    return sum(Q(a,28)*comb(j,k)*x**(j-k)*y**k
               for j,a in [(2,1),(3,-2),(4,29)] if j>=k)


def score(R,r):
    b = [R-2*v for v in r]
    a = Q(sum(b),21)
    assert min(b)+a>=0
    m = Q(max(abs(x) for x in b+[a]),29)
    assert m<=Q(R,29)
    delta = R-sum(x*(x+a)/29 for x in b)
    B = (sum(x**4 for x in b)+21*a**4)/29**3
    assert delta>=0
    y = Q(29-R,29*16)
    lo = Q(R,29)
    def f(v): return v**4+(v-v*v)**2/28
    def g(v):
        return f(v)+28*f((R-v)/28)-B-delta*(v*v+2*m*v+3*m*m)
    values = []
    for i in range(16):
        x = lo+i*y
        p = [f_coeff(x,y,k)+28*f_coeff((R-x)/28,-y/28,k) for k in range(5)]
        p[0] -= B+delta*(x*x+2*m*x+3*m*m)
        p[1] -= 2*delta*y*(x+m)
        p[2] -= delta*y*y
        c = [sum(comb(j,k)*p[k]/comb(4,k) for k in range(j+1)) for j in range(5)]
        for u in map(lambda h: Q(h,4),range(5)):
            assert g(x+y*u)==sum(comb(4,j)*v*u**j*(1-u)**(4-j) for j,v in enumerate(c))
        values += [(v,i,j) for j,v in enumerate(c)]
    return min(values),g(lo)


def main(path):
    with Path(path).open(encoding='utf-8-sig') as f:
        rows = [d for d in csv.DictReader(f) if d['N']=='29' and d['residual29_record']]
    assert len(rows)==213
    getr = lambda d: list(map(int,[d[f'r{i}'] for i in range(1,9)]))
    neg = []
    extra = []
    hits = []
    pair = {10:[],11:[],12:[]}
    print('record sector R profile min_Bernstein subinterval index')
    for d in rows:
        r = getr(d)
        R = int(d['R'])
        idx = int(d['residual29_record'])
        sector = d['sector']
        assert sum(r)==int(d['S'])==3*R-8+int(d['sigma'])
        if d['sigma']=='-2':
            (v,i,j),_ = score(R,r)
            assert v>Q(1,250)
            print(idx,sector,R,''.join(map(str,r)),v,i,j)
            hits.append((idx,sector))
        elif sector=='L' and d['sigma']=='-1':
            costs = [4*(R+1-a)-2*b for i,a in enumerate(r) for j,b in enumerate(r) if i!=j]
            pair[R].append(max(costs))
            if idx==9:
                assert min(costs)==20 and max(costs)==38
            (b,i,j),v = score(R,r)
            if b>0:
                extra.append(idx)
                print(idx,sector,R,"".join(map(str,r)),b,i,j,"additional exit")
            if v<=0:
                neg.append((idx,v))
    assert len(hits)==20 and sum(t=='L' for _,t in hits)==17
    assert sum(map(len,pair.values()))==20
    assert [min(pair[R]) for R in pair]==[32,30,34]
    print('min over profiles of max over ordered pairs',*[min(pair[R]) for R in pair])
    assert extra==[9,11,15,24,32]
    assert neg
    print('non-exclusion control record',neg[0][0],'g(R/29)',neg[0][1])


if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'data/bridge.csv')

