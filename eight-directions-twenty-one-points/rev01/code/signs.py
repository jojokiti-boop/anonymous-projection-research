#!/usr/bin/env python3
"""Conservative trace and sign filters. Use only n=21, R=19 or 20."""
import csv,io,sys
from pathlib import Path
from collections import Counter
from itertools import combinations,product
if not __debug__: raise RuntimeError('omit -O')
data=Path(__file__).resolve().parents[1]/'data'
def possible(k,t,nu):
    # Existence for some cycle count j >= k in the exact scalar envelope.
    for j in range(max(1,k),11):
        m=max(0,3*j-21)
        c=3*j-m
        if t<=c or (t-c)**2<=(21-j-nu)*(168-14*j+4*m):return True
    return False
def passes(p,v,r,s):
    T=8*r-2*s
    if r==19:
        # Cauchy on the common completions after removing the constant vector
        if (T+8-2*min(v.count(0),v.count(1)))**2>20*104:return False
    for i,j in combinations(range(8),2):
        nu=int(v[i]!=v[j])
        k=21-p[i]-p[j]-nu
        if r==20:
            if not possible(k,T+8,0):return False
        else:
            if nu and not possible(k,T+8,1):return False
            for sign in {v[i],v[j]}:
                if not possible(k,T+16-2*(8-v.count(sign)),0):return False
    return True
sio=io.StringIO()
wr=csv.writer(sio,lineterminator='\n')
wr.writerow('R S profile tested passed masks'.split())
total=Counter();kept=Counter();nt=0
with (data/'common.csv').open(encoding='ascii') as f:
    for row in csv.DictReader(f):
        r,s=int(row['R']),int(row['S'])
        if r<19:continue
        p=tuple(map(int,row['profile'].split()))
        labels=[(0,)+v for v in product(range(2),repeat=7)] if r==19 else [(0,)*8]
        sel=[''.join(map(str,v)) for v in labels if passes(p,v,r,s)]
        wr.writerow([r,s,row['profile'],len(labels),len(sel),' '.join(sel)])
        total[r,s]+=1
        kept[r,s]+=bool(sel)
        nt+=len(labels)
print('Rank, sum, prior profiles and profiles passing only these sign tests')
for key in sorted(total):print(*key,total[key],kept[key])
print('PASS',nt,'sign words including the full-rank cases. Surviving masks do not imply realizability.')
b=sio.getvalue().encode('ascii')
path=data/'signs.csv'
if sys.argv[1:]==['--emit']:path.write_bytes(b)
assert b==path.read_bytes()

