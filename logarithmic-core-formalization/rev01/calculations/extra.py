"""Earliest advantage over the optimized two-term test within a one-row improvement."""
from optimal import classify,floorB,OUT
from math import comb
import json
def even_floor(B,k):
    l,u=0,2**((B.bit_length()+k-1)//k)
    while u-l>1:
        t=(l+u)//2
        if t**k<=B:l=t
        else:u=t
    return 2*(l//2)
def two(k,m):
    d=k-1
    for e in [16,32,64,96,160]:
        b=1<<e
        def p(t):return d*b**k-m*t*b**d-(m-d)*t**k
        l,u=0,b
        while u-l>1:
            t=(l+u)//2
            if p(t)>0:l=t
            else:u=t
        assert p(l)>0>=p(u) and 0<l<u<b
        H=(2*b**k)**m
        D=(b**k+l**k)**m*b**(k*d)
        n=even_floor(H*(b**d+l**d)**k//D,k)
        if H*(b**d+u**d)**k < (n+2)**k*D:
            return n,l,e
    raise ArithmeticError
def search(k):
    # Small N were classified separately. Only k=2 has any successes.
    res=[]
    start=2*k if k==2 else 4*k-1
    for m in range(start,1100):
        v,l,e=two(k,m)
        N=max(2 if k==2 else 16,v+2)
        assert N**k>2**m
        if N**k>2**(m+1):
            res.append([m,v,l,e,None])
            continue
        if N<16:
            # Exactly the k=2 rows with N < 16, refer to independently verified inputs.
            rec=next(r for r in data["search"][str(k)]["small"] if r[1]==N)
            assert rec[0]==m and rec[2]=="negative"
            res.append([m,v,l,e,'small'])
            continue
        r=classify(k,m,N)
        res.append([m,v,l,e,r])
        if r[2]:
            print('k',k,'first n',N//2,'certificate',res[-1],flush=True)
            return res
    raise ArithmeticError
if __name__=='__main__':
    data=json.loads(OUT.read_text())
    result={k:search(k) for k in range(2,7)}
    OUT.with_name('extra.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
