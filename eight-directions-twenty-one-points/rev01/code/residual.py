#!/usr/bin/env python3
"""Exact residual upper bounds and branch certificates for 8D21."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import csv,io,sys
if not __debug__:raise RuntimeError("omit -O")
data=Path(__file__).resolve().parents[1]/'data'
def out(name,header,rows):
    s=io.StringIO()
    w=csv.writer(s,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    b=s.getvalue().encode('ascii')
    f=data/(name+'.csv')
    if sys.argv[1:]==['--emit']:f.write_bytes(b)
    assert f.read_bytes()==b,name
    print('PASS',f.name,len(rows))
F=[sum(i.bit_count() for i in range(t)) for t in range(43)]
@cache
def D(a,t):
    if t==0:return 0
    return max(F[j]+D(a,t-j) for j in range(1,1+min(a,t)))
def choices(n,k):
    for e in range(1,n):
        charge=e+D(n-e,e)
        prev=B(n-e,k-1)
        if prev is None: continue
        total=prev+charge
        if k*e<=total:
            yield e,charge,total
@cache
def B(n,k):
    if k==0:return 0 if n==1 else None
    if k>=n:return None
    ans=max(v for e,d,v in choices(n,k))
    assert ans<=F[n]
    return ans
@cache
def C(n,k,A):
    if k<=4:return min(A,B(n,k))
    return max(d+C(n-e,k-1,A) for e,d,v in choices(n,k))
def main():
    layers=[]
    for p,n in [(6,7),(7,10)]:
        assert all(2*F[j]<(p-2)*j for j in range(1,2*n+1))
        for r in range((p+2)//2,n):
            t=p*r-2*(r+F[r])
            rhs=p*(n-p)*r
            assert t>0 and t*t>rhs
            layers.append([p,n,r,F[r],t,t*t,rhs,t*t-rhs])
    assert [k*(9-p) for k,p in zip((5,6,8,11),(4,5,6,7))]==[25,24,24,22]
    out('layers','p n_bound R F minT square rhs gap',layers)
    grid=[];bounds=[];arcs=[];proof=[];gproof=[]
    for n in range(1,21):
        for k in range(0,n):
            ok=list(choices(n,k)) if k else []
            grid.append([n,k,B(n,k),' '.join(str(e) for e,d,v in ok)])
    out('support','n active upper permitted_e',grid)
    for r in range(5,21):
        minimum=4*r-isqrt(26*r)
        for s in range(minimum,r+F[r]+1):
            u=s-r;A=2*(u+9)//3
            for n in range(5,r+1):
                for k in range(4,n):
                    c=C(n,k,A)
                    assert c<=B(n,k)
                    bounds.append([r,s,n,k,A,B(n,k),c])
                    if k==4:continue
                    for e in range(1,n-k+1):
                        b=B(n-e,k-1)
                        d=e+D(n-e,e)
                        v=b+d
                        ok=k*e<=v
                        sub=C(n-e,k-1,A)
                        arcs.append([r,s,n,k,e,n-e,b,d,v,k*e,int(ok),sub,sub+d if ok else ''])
            mx=max((B(r,k) for k in range(6,r)),default=None)
            best=max((C(r,k,A) for k in range(6,r)),default=None)
            assert best is None or best<u
            proof.append([r,s,u,A,mx,best,u-best if best is not None else None])
            # Proof by bit faces. At most seven graph edges. Independent of C.
            q=s-3*r+8
            e=4*r-15-s
            triangles=[0,0,0,1,1,2,4,4]
            assert e<=7 and q>=2
            if e>=0 and q<=triangles[e]:
                assert (r,s,e,q)==(17,47,6,4)
                assert 12*(8*r-2*s)-8*35>21*r-Q((8*r-2*s)**2,13)
            if r>=16:assert A+F[r-15]<u
            gproof.append([r,s,u,A+F[r-15] if r>=16 else None,q,e,triangles[e] if e>=0 else None,
                           'parity' if (r,s)==(17,47) else 'edge count' if e<0 else 'triangle count'])
    assert len(proof)==42
    out('residual','R S required top4 uncapped capped gap',proof)
    out('states','R S n active top4 uncapped capped',bounds)
    out('branches','R S n active e zero previous_B charge raw_upper minimum_raw allowed previous_C capped_upper',arcs)
    out('graph_proof','R S required fourface_upper min_triples max_edges triangle_upper route',gproof)
    print('First two ranks cannot contain six unit derivatives. Remaining 38 rows all strict.')
    for row in proof:
        if row[0]>=17:print('R S U A B C gap',*row)
    print('PASS all 42 cases by both numerical tests. Proof of the six units is mathematical.')
if __name__=='__main__':main()

