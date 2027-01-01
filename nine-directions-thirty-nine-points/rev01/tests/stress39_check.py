"""Check the rank-three proof without importing the paired search.
Usage: python3 -B stress39_check.py rows39.json stress39.csv
"""
import csv
import itertools
import json
import sys
from pathlib import Path
from collections import Counter
from functools import lru_cache


def check(q,m):
    if not q:
        raise ValueError(m)


def skew_cap(h):
    # Counts of entries in low levels, no preliminary sort of h.
    n0=h.count(0)
    n1=n0+h.count(1)
    n2=n1+h.count(2)
    admitted={0,1}
    if n0<=1:
        admitted.add(2)
    if (n0==0 or n1<=1) and (n1<=2 or n2<=5):
        admitted.add(3)
    if n0==0 and n1<=1 and n2<=8 and (n1==0 or n2<=5):
        admitted.add(4)
    if n1==0 and n2<=4:
        admitted.add(5)
    if n2==0:
        admitted.add(6)
    return max(admitted)


def credits0(R,a):
    # Labelled component nullities from scratch, no quotient by permutations.
    h=R-8
    check(sum(j>1 for j in a)>=5,'pencil guard')
    cap=h+sum((h//(2*m))*m+max(0,h%(2*m)-m) for m in (1,2,4,8,16,32))
    d=1-2*R+sum(a)
    ranges=[range(max(1,u-1)) for u in a]
    for sigma in itertools.product(*ranges):
        if sum(sigma)>cap:
            continue
        y=sorted(sigma,reverse=True)
        needed=max(0,d-y[8]-y[7]-y[4])
        if needed>6:
            continue
        rho=tuple(j-z-1 for j,z in zip(a,sigma))
        if needed>skew_cap(rho):
            continue
        desc=sorted(rho,reverse=True)
        yield sum(rho)-sum(desc[j] for j in (0,1,5))


@lru_cache(None)
def credits(R,a):
    return set(credits0(R,a))


def words(q):
    # Use 0 for an auxiliary and 1,...,6 for slope groups.
    def visit(w,m):
        left=q-len(w)
        if left+m<6:
            return
        if left==0:
            yield w
            return
        for v in range(min(m+1,6)+1):
            yield from visit(w+[v],max(v,m))
    yield from visit([],0)


def demands(row):
    r,R,S,a,(q,e,f,t,g,b),x=row
    check(q==len(x) and t==g==0 and q+2*e+3*f==sum(x)==S-R+b,'order guard')
    y=list(reversed(a))
    del y[5]
    y=y[2:]
    for w in words(q):
        bundles=[[u for u,s in zip(x,w) if s==i] for i in range(1,7)]
        masses=sorted(map(sum,bundles),reverse=True)
        if sum(min(u,v) for u,v in zip(masses,y))<S-R:
            continue
        check(0 not in w and q in (6,7),'unused bit or unexpected grouping')
        if q==6:
            yield 'ordinary',S-R-6-3*f
        else:
            pair,=[t for t in bundles if len(t)==2]
            check(b==0 and min(pair) in (1,2),'unexpected bit frequency')
            if min(pair)==1:
                yield 'square',S-R-6-3*f
            else:
                yield 'mixed',S-R-6-3*f-3


def exit_for(row):
    r,R,S,a,p,x=row
    if r!=3 or R<10 or (R==10 and S!=22):
        return
    if (R,S) in ((11,23),(12,26)):
        T=9*R-2*S
        W=270*R-T*T
        V=(270*R-30*T)*(270*R+9*T)-39*270*W
        check(W>=0 and V>0 and V*V>39**3*270*W*T*T,'scalar signs')
        yield 'K-scalar',''
        return
    if a[0]+a[1]+a[4]+2*R<S+4:
        yield 'K-three',''
        return
    ys=credits(R,tuple(a))
    if not ys:
        yield 'K-skew',''
        return
    seen=set(demands(row))
    if not seen:
        yield 'K-groups',''
    for name,req in seen:
        check(all(y<req for y in ys),(row,name,ys,req))
        yield 'K-order',name


def main(source,table):
    data=json.loads(Path(source).read_text())
    if isinstance(data,dict):
        data=data['rows']
    check(len(data)==5105 and data==sorted(data),'input order')
    expected=Counter((i,*row[:3],name,w) for i,row in enumerate(data) for name,w in exit_for(row))
    with Path(table).open() as f:
        observed=Counter((int(e['raw0']),int(e['r']),int(e['R']),int(e['S']),e['rule'],e['reading'])
                         for e in csv.DictReader(f))
    check(expected==observed and len(expected)==2365,'rank-three coverage')
    check(sum(k[-1]=='mixed' for k in expected)==2 and len({k[0] for k in expected})==2364,'splits')
    print('PASS stress39_check',len(expected),'branches',credits.cache_info())


if __name__=='__main__':
    main(*sys.argv[1:])
