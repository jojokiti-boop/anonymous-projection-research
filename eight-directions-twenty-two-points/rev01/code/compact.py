#!/usr/bin/env python3
"""Read back the geometric certificates, check rational products, print a small witness per interval."""
import csv, itertools, math
from pathlib import Path
if not __debug__:raise SystemExit("omit -O")
d=Path(__file__).resolve().parents[1]/'data'
def rows(n):
    with (d/(n+'.csv')).open(encoding='ascii') as f:return list(csv.DictReader(f))
def parse(s):return [int(z) for z in s.split()]
def strict(p):
    if not any(p):return 0
    if min(p)>=0:return 1
    if max(p)<=0:return -1
    raise AssertionError('uncertified sign')
def product(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def fmt(p):return '['+','.join(map(str,p))+']'
def shrink(a):
    if not any(a):return '0'
    b=a.copy()
    k=0
    while sum((-1)**i*x for i,x in enumerate(b))==0:
        for j in range(1,len(b)):b[j]-=b[j-1]
        assert b.pop()==0
        k+=1
    assert k>=29 and strict(b)==strict(a)
    assert product([math.comb(k,i) for i in range(k+1)],b)==a
    return 'D^'+str(k-29)+'*'+fmt(b)
a=rows('comparisons')
b=rows('partners')
assert len(a)==134 and len(b)==11
print('In [a,b,c,...] entries multiply 1,y,y^2,...  D=1+y. Domain y>0.')
print('C/D. Each pair of wall paths must give the same ratio. One strict gap per interval follows.')
seen=set()
for key,g in itertools.groupby(a,lambda r:(r['case'],r['interval'])):
    assert key not in seen
    seen.add(key)
    group=list(g)
    for r in group:
        p,q,s,t,u=[parse(r[name]) for name in ['numerator1','denominator1','numerator2','denominator2','discrepancy']]
        assert all(strict(z)==1 for z in [p,q,s,t])
        v=[x-y for x,y in itertools.zip_longest(product(p,t),product(q,s),fillvalue=0)]
        while v and not v[-1]:v.pop()
        assert v==u and strict(u)==int(r['sign'])!=0
        c,e=r['path1'].split(),r['path2'].split()
        assert (c[0],c[-1])==(e[0],e[-1])
    r=min(group,key=lambda z:len(z['path1']+z['path2']+z['discrepancy']))
    print(*key,fmt(parse(r['discrepancy'])))
    print(' ',r['path1'])
    print(' ',r['path2'])
assert len(seen)==7
print('B. Divide by D^29. Vertex, cross coordinate, coefficients of the two positive scales.')
assert len({r['vertex'] for r in b})==11
for r in b:
    p,q=[parse(r['coefficient'+i]) for i in '01']
    i,j=strict(p),strict(q)
    assert i*j>=0 and i+j and [i,j]==[int(r['sign'+k]) for k in '01']
    path=r['path'].split()
    assert path[0]=='c-+------' and path[-1]==r['vertex'] and path[-1][-1]=='+'
    assert path[-1].count('-')%2==0
    assert all(sum(a!=b for a,b in zip(x,y))==1 for x,y in zip(path,path[1:]))
    print(r['vertex'],r['component'],shrink(p),shrink(q))
print('PASS exact cross multiplication and binomial coefficient reconstruction.')

