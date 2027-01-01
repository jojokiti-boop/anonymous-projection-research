"""Finite side conditions of L1-L4, N19, N6 and F, Python 3.10+.
Run: python3 low39.py rows39.json D38_Rev01_Release.zip
May instead use the D37 release ZIP, D37 directory or E6.json as second argument.
The hypotheses of F (fifth vanishing and existence of the triple) are separate.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys
from zipfile import ZipFile


def require(b, message):
    if not b:
        raise ValueError(message)


def e6(source):
    if source.is_dir():
        source = source / 'certificates' / 'E6.json'
    raw = source.read_bytes()
    while raw.startswith(b'PK'):
        with ZipFile(BytesIO(raw)) as z:
            p, = (p for p in z.namelist()
                  if p.endswith(('/certificates/E6.json', '/reference/D37_Rev01_Release.zip')))
            raw = z.read(p)
    require(sha256(raw).hexdigest() == '9f16af756d87ec7574195e829c5d34a5c81e54faf523593e829eedd11ab14c74',
            'E6 input mismatch')
    return json.loads(raw)


def solve(pattern, nodes):
    # Interlace X,Y with positive and then negative sites. Pin first positive.
    pivots = {}
    equations = []
    for p, z in zip(pattern, nodes, strict=True):
        require(sorted(p) == list(range(6)), 'E6 permutation')
        for i, j in enumerate(p):
            vec = [0] * 24
            vec[2*i:2*i+2] = [1,z]
            vec[12+2*j:14+2*j] = [-1,-z]
            v = list(map(Fraction, vec[2:]))
            equations.append(v)
            for k in range(22):
                if v[k] == 0:
                    continue
                if k in pivots:
                    v = [a-v[k]*b for a,b in zip(v, pivots[k])]
                else:
                    pivots[k] = [a/v[k] for a in v]
                    break
    require(len(pivots) == 21, 'E6 rank')
    x = [Fraction(1)]*22
    for k in sorted(pivots, reverse=True):
        x[k] = -sum(a*b for a,b in zip(pivots[k][k+1:],x[k+1:]))
    require(all(not sum(a*b for a,b in zip(row,x)) for row in equations), 'E6 substitution')
    y = [0]+x[1::2]
    disps = [[y[i]-y[6+j] for i,j in enumerate(p)] for p in pattern]
    require(all(all(v) for v in disps), 'zero displacement')
    return disps


def displacement(pattern, a, b):
    first, second = solve(pattern,a), solve(pattern,b)
    for x,y in zip(first,second):
        exceptional = [(i,j) for i,j in combinations(range(6),2) if x[i]*y[j]==x[j]*y[i]]
        require(sorted(k for ij in exceptional for k in ij)==list(range(6)), 'E6 paired minors')
        require(all(any(x[i]*y[j] != x[j]*y[i] for i,j in combinations(t,2))
                    for t in combinations(range(6),3)), 'E6 triple')


def partitions(n, lo):
    if not n:
        yield ()
    for j in range(lo,n+1):
        for parts in partitions(n-j,j):
            yield (j,)+parts


def budgets():
    for q,d,need in [(9,5,12),(11,6,24),(12,6,18),(13,6,24)]:
        cases = [(sum(n*n//4 for n in (z,)+parts),z,parts)
                 for z in range(q+1) for parts in partitions(q-z,1) if len(parts)>=q-d-1]
        candidates = [case for case in cases if case[0]>=need]
        require(max(c[0] for c in cases)==(12 if q==9 else 16), 'pair maximum')
        require(candidates==([(12,0,(1,1,7))] if q==9 else []), 'pair possibilities')
        print('L2 q,d,maximum,threshold,exceptions', q,d,max(c[0] for c in cases),need,candidates)
    minimum = min((R-s+1)*(9 if s==3 else (p-s+2)*2**(s-2))
                  for R in range(7,39) for p in range(5,10) for s in range(3,min(p,R)+1)
                  if s>3 or p==5)
    require(minimum==45,'chambers')
    opts = [(d,q,p,t) for d,q,p,t in product(range(4,9),range(5,10),range(1,10),range(1,10))
            if 2*t+2<=p<=q and d<=t+q-p and 6*q-2*p<=39]
    require(len(opts)==4 and all(d==t+q-p and 4*p+8*(q-p)>39 for d,q,p,t in opts),'F affine')
    masses = [a for a in combinations_with_replacement(range(6,10),6) if sum(a)==39]
    require(masses==[(6,6,6,6,6,9),(6,6,6,6,7,8),(6,6,6,7,7,7)], 'F masses')
    print('F affine and masses',opts,masses)
    for k,lo,want in [(4,8,[(8,8,8,15)]),(3,12,[(12,12,15)]),
                      (2,16,[(16,23),(17,22),(18,21),(19,20)])]:
        possible = [v for v in combinations_with_replacement((j for j in range(lo,24)
                     if j not in (9,10,11,13)),k) if sum(v)==39]
        require(possible==want,'N6 layers')
        print('N6',k,'layers',possible)
    five = [v for v in combinations_with_replacement((4,6,7),5) if sum(v)<=23]
    require(five==[(4,4,4,4,4),(4,4,4,4,6),(4,4,4,4,7)],'N6 five-value slices')


def rule(row):
    r,R,S,a,signature,_ = row
    p = a.count(1)
    if R>9 and p<3:
        return None
    require(R>=8 and len(a)==9 and a==sorted(a) and a[0]>=1 and sum(a)==S, 'shape')
    if R==8:
        require(S in (15,16) and p>=2,'R8')
        if S==16 and p<=3:
            require(r==3 and a in ([1]*2+[2]*7,[1]*3+[2]*5+[3]),'L4')
            return 'L4'
        require(p>=4 or (p==3 and S==15 and a.count(2)==6),'L3 R8')
        return 'L3'
    if R==9:
        require(S in (17,18,19),'R9')
        if S==19:
            require(r==3 and signature==[6,2,0,0,0,0],'N19 profile')
            if p>=4:
                return 'L3'
            require(sum(x>2 for x in a)<=4,'N19 plane in support')
            return 'N19'
        if p<3:
            require(''.join(str(x) for x in a) in ('122222222','112222223','222222222',
                                                     '122222223','112222224','112222233'),'N6')
            return 'N6'
    require(p>=4 or (p==3 and sum(2<=x<=R-7 for x in a)>=3),'L3 outside')
    return 'L3'


def triple(rows):
    counts=Counter()
    for r,R,S,a,*_ in rows:
        p=a.count(1)
        if (R,S) not in ((10,20),(10,21),(11,24)) or p>2:
            continue
        counts[R,S]+=1
        planes=a.count(2)
        small=sum(x<=3 for x in a)
        if p==2:
            require(small>=4,'two lines')
        elif p==1:
            require(planes>=4 if R==10 else planes>=1 and small>=5,'one line')
        else:
            require(planes>=6 if R==10 else planes>=2 and small>=6,'no lines')
    require(counts=={(10,20):52,(10,21):72,(11,24):185},'triple count')
    print('F direct triples independent of moment test', sorted(counts.items()))


def main():
    patterns = e6(Path(sys.argv[2]))
    require(len(patterns)==6,'E6 size')
    a,b = (0,1,4,9,16),(1,3,8,21,55)
    for p in patterns:
        displacement(p,a,b)
    print('L1 twelve rank-21 systems, 30 paired-minor tests, 600 triples passed')
    for alt,reason in [(a,'E6 paired minors'), ((0,)*5,'E6 rank')]:
        try:
            displacement(patterns[0],a,alt)
        except ValueError as exc:
            require(str(exc)==reason,'wrong control')
            print('negative control rejected',reason)
        else:
            raise RuntimeError('negative control accepted')
    budgets()
    rows=json.loads(Path(sys.argv[1]).read_bytes())
    if isinstance(rows,dict):
        rows=rows['rows']
    require(len(rows)==5105,'census length')
    triple(rows)
    counts=Counter((row[1],rule(row)) for row in rows if row[1]<=9 or row[3].count(1)>=3)
    print('all R<=9 or >=3 lines',sorted(counts.items()))
    require(sum(counts.values())==167 and all(k[1] for k in counts),'low coverage')


if __name__=='__main__':
    main()
