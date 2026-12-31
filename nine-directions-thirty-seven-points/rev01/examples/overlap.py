"""Deterministic checks for the 59-per-sign Fano example.
Python 3.10+, standard library, run without optimization.
"""
from collections import Counter
from itertools import combinations, permutations
from math import prod
import json
from pathlib import Path
import sys

def orbit():
    codes=range(7)
    initial=[t for t in combinations(codes,3) if (t[0]+1)^(t[1]+1)^(t[2]+1)==0]
    F={}
    for p in permutations(codes):
        G=tuple(sorted(tuple(sorted(p[j] for j in t)) for t in initial))
        sign=(-1)**sum(a>b for a,b in combinations(p,2))
        assert F.setdefault(G,sign)==sign
    assert Counter(F.values())=={-1:15,1:15}
    return F

def plus(p,q):
    return (p[0]+q[0],p[1]+q[1])
def minus(p,q):
    return (p[0]-q[0],p[1]-q[1])
def scale(c,p):
    return (c*p[0],c*p[1])
def pi(t,p):
    return p[0]+t*p[1]

def main():
    D=orbit()
    I=range(7)
    z=[2,5,19,41,29,67,125,179,317]
    s,t=z[-2:]
    def site(G):
        return (sum(prod(z[j] for j in I if j not in a) for a in G),
                sum(prod(z[j] for j in a) for a in G))
    mu={site(G):e for G,e in D.items()}
    assert len(mu)==30
    def report(c,u):
        d=Counter()
        for p,e in c.items():
            d[pi(u,p)]+=e
        return {k:v for k,v in d.items() if v!=0}
    assert all(not report(mu,h) for h in z[:7])
    a,b=next((a,b) for a in mu for b in mu if mu[a]==1 and mu[b]==-1 and pi(z[0],a)==pi(z[0],b))
    c=t-s
    h=minus(a,b)
    u=scale(pi(t,h),(-s,1))
    v=scale(-pi(s,h),(-t,1))
    assert pi(s,u)==pi(t,v)==0 and plus(u,v)==scale(c,h)
    assert u!=(0,0) and v!=(0,0)
    corners=[((0,0),1),(u,-1),(v,-1),(plus(u,v),1)]
    def make(C):
        d=Counter()
        for q,e in C:
            for p,f in mu.items():
                d[plus(q,scale(c,p))]+=e*f
        return {p:e for p,e in d.items() if e}
    out=make(corners)
    assert Counter(out.values())=={1:59,-1:59}
    assert all(not report(out,h) for h in z)
    assert report(out,431)
    # An invalid corner perturbation preserves the first seven rows.
    bad=make(corners[:3]+[(plus((1,0),plus(u,v)),1)])
    assert all(not report(bad,h) for h in z[:7])
    assert all(report(bad,h) for h in z[7:])
    print('59 + 59 distinct sites, all nine scalar histograms equal, tenth slope 431 separates')
    print('Corner perturbation, rows 1..7 still equal, both added rows differ')
    return dict(nodes=z,axis_scale=c,a=a,b=b,u=u,v=v,
                positive=sorted(p for p,e in out.items() if e==1),
                negative=sorted(p for p,e in out.items() if e==-1),
                separating_node=431)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data=json.dumps(main(),sort_keys=True,separators=(',',':'))+'\n'
    file=Path(__file__).with_name('overlap.json')
    if '--generate' in sys.argv:
        file.write_text(data)
    assert file.read_text()==data
    print('PASS')
