"""D39. Paired stress test for physical rank three. Python >=3.10.
Usage: python3 -B stress39.py rows39.json stress39.csv
Retains necessary conditions only, in the priority order in Stress39.md.
"""
import csv, hashlib, json, sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path


def ensure(condition, context):
    if not condition:
        raise ValueError(context)


def capacity(u):
    return sum(1+j.bit_count() for j in range(u))


def triple(y):
    x = sorted(y)
    return x[0] + x[1] + x[4]


def skew(dim, asc):
    # Contraction ranks are bounded above by the corresponding rho.
    if dim <= 1:
        return True
    if dim == 2:
        return asc[1] > 0
    if dim == 3:
        return (asc[0] > 0 or asc[1] >= 2) and (asc[2] >= 2 or asc[5] >= 3)
    if dim == 4:
        return asc[0] >= 1 and asc[1] >= 2 and asc[8] >= 3 and (asc[0] >= 2 or asc[5] >= 3)
    if dim == 5:
        return asc[0] >= 2 and asc[4] >= 3
    return dim == 6 and asc[0] >= 3


@cache
def best(R, a, use_H=True, use_three=True):
    """Maximum possible sum of the six active rho caps. -1 means empty."""
    d = sum(a)+1-2*R
    ensure(d >= 1 and sum(u>1 for u in a) >= 5,'rank guard')
    maxload = capacity(R-8)
    record = -1
    groups = []
    for u,n in sorted(Counter(a).items()):
        groups.append(list(combinations_with_replacement(range(1,u) if u>1 else [0], n)))
    for group in product(*groups):
        rho = sum(group, ())
        sigma = sorted(u-1-v for u,v in zip(a,rho))
        if use_H and sum(sigma)>maxload:
            continue
        kmax = triple(sigma) + (0 if use_three else sigma[5])
        rhos = sorted(rho)
        if any(skew(l,rhos) for l in range(max(0,d-kmax),min(6,d)+1)):
            record = max(record,sum(rhos[:3])+sum(rhos[4:7]))
    return record


def group_bits(xs, slack, caps):
    """Allow deletion of auxiliary bits and any frequency mergers into six groups."""
    if len(xs)==6:
        if sum(max(u-c,0) for u,c in zip(sorted(xs),caps))<=slack:
            yield ()
        return
    for i,u in enumerate(xs):
        rest = xs[:i]+xs[i+1:]
        if u <= slack:
            for tail in group_bits(rest, slack-u, caps):
                yield (-u,)+tail
        for j,v in enumerate(rest):
            if u<=v:
                reduced = rest[:j]+[u+v]+rest[j+1:]
                for tail in group_bits(reduced,slack,caps):
                    yield (u,)+tail


def scalar(R,S):
    T = 9*R-2*S
    c = Fraction(T,270)
    E = R-T*c
    U = (R-30*c)*(R+9*c)/39-E
    return R-7<=5 and E>=0 and U>0 and U**2>39*E*c*c


def classify(i,row):
    r,R,S,a,p,x = row
    if r!=3 or not (R>=11 or (R,S)==(10,22)):
        return
    key = (i,r,R,S)
    if (R,S) in {(11,23),(12,26)}:
        ensure(scalar(R,S),key)
        yield (*key,'K-scalar','')
        return
    d = S+1-2*R
    if d>triple(a)-3:
        yield (*key,'K-three','')
        return
    bound = best(R,tuple(a))
    if bound < 0:
        yield (*key,'K-skew','')
        return
    q,e,f,t,g,b = p
    ensure(g==t==0 and len(x)==q and sum(x)==S-R+b,key)
    choices = set(group_bits(x,b,a[:3]+a[4:7]))
    if not choices:
        yield (*key,'K-groups','')
        return
    for choice in sorted(choices):
        ensure(choice in {(),(1,),(2,)} and (not choice or b==0),key)
        ordinary = {():'ordinary',(1,):'square',(2,):'mixed'}[choice]
        required = S-R-6-3*(f+int(choice==(2,)))
        ensure(bound<required,(key,choice,bound,required))
        yield (*key,'K-order',ordinary)


def main(src,dst):
    data=json.loads(Path(src).read_bytes())
    if isinstance(data,dict):
        data=data['rows']
    ensure(hashlib.sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest()==
           '257fef6e1280c5f4e1901077cb804932d1361b642b5d3bd100b03617e860d893','wrong census')
    result=[z for i,row in enumerate(data) for z in classify(i,row)]
    stats=Counter(z[4] for z in result)
    ensure(len(set(z[0] for z in result))==2364 and len(result)==2365,stats)
    ensure(stats=={'K-scalar':86, 'K-three':1376,'K-skew':790,'K-groups':16,'K-order':97},stats)
    with Path(dst).open('w',encoding='ascii',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['raw0','r','R','S','rule','reading'])
        writer.writerows(result)
    print('stress39',stats,Counter(z[5] for z in result if z[5]))
    a=(4,)*9
    y=(2,2,2,2,2,3,3,3,5)
    ensure(best(11,y,True,False)==6 and best(11,y)<0,"triple relaxation control")
    ensure(best(15,a,False)>=6 and best(15,a)<6,'H relaxation control')
    ensure(not scalar(12,27) and not scalar(10,20),'scalar sign control')
    print('PASS stress39 paired enumeration with load and sign controls')


if __name__=='__main__':
    main(*sys.argv[1:])
