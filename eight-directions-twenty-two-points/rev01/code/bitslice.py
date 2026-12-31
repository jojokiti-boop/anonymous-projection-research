#!/usr/bin/env python3
"""Independent frequency-vector recursion for both halves of each binary slice."""
from functools import cache
from itertools import product
from math import isqrt,comb
if not __debug__:raise RuntimeError('omit -O')

@cache
def F(n):return sum(i.bit_count() for i in range(n))

def profiles(k,total,lo,hi):
    if k==0:
        if total==0:yield ()
        return
    for a in range(max(lo,total-hi*(k-1)),min(hi,total//k)+1):
        for tail in profiles(k-1,total-a,a,hi):yield (a,)+tail

def rows():
    for r in range(5,22):
        for s in range(4*r-isqrt(28*r),r+F(r)+1):
            t=8*r-2*s
            assert t>0
            w=308*r-t*t
            p=[x for x in profiles(8,s,1,r-1) if x[0]+x[1]>=r-10 and x[-1]+x[-2]<=r
               and 14*sum(max(0,r-2*y)**2 for y in x)<=w]
            yield r,s,p

def caps(x,k):return x[:1]+x[7-k:6]

@cache
def possible(n,v):
    m=len(v)
    if m==0:return n==1
    if not m<n<=2**m or v[-1]>min(n//2,n-m) or sum(v)>F(n):return False
    for i,e in enumerate(v):
        if i and v[i-1]==e:continue
        y=v[:i]+v[i+1:]
        if sum(y)>F(n-e)+F(e):return False
        if not feasible_split(n,e,y):return False
    return True

def feasible_split(n,e,y):
    # w counts the positive side after deleting the distinguished bit.
    for w in product(*(range(min(e//2,t//2)+1) for t in y)):
        if not e-1<=sum(w)<=F(e) or sum(y)-sum(w)>F(n-e):continue
        if any(y[j]==y[j+1] and w[j]>w[j+1] for j in range(len(y)-1)):continue
        u=tuple(sorted(a-b for a,b in zip(y,w)))
        if not possible(n-e,u):continue
        if possible(e,tuple(sorted(b for b in w if b))):return True
    return False

def vecs(n,m,u):
    for s in range(u,F(n)+1):
        for v in profiles(m,s,1,min(n-m,n//2)):
            if not all(F(n-e)+e+F(e)>=s for e in set(v)):continue
            if possible(n,v):yield v

def main():
    survivors=[]
    count=0
    print("R S Gram_and_pair_profiles binary_vectors survivors")
    for r,s,p in rows():
        count+=1
        nstates=0
        before=len(survivors)
        u=s-r
        for m in range(1,r):
            k=min(m,6)
            pp=[(x,caps(x,k)) for x in p if sum(caps(x,k))>=u]
            if not pp:continue
            for v in vecs(r,m,u):
                nstates+=1
                for x,c in pp:
                    if all(sum(c[k-j:])+sum(v[:m-j])>=u for j in range(1,k+1)):
                        survivors.append((r,s,x,v))
        print(r,s,len(p),nstates,len(survivors)-before)
    assert count==55
    assert survivors==[(5,9,(1,)*7+(2,),(1,)*4),(6,12,(1,)*4+(2,)*4,(1,1,2,2))]
    print("PASS binary recursion. Remaining small rows",survivors)
    for n in range(1,22):
        v=tuple(sorted(sum((i>>j)&1 for i in range(n)) for j in range((n-1).bit_length())))
        assert possible(n,v)
    print("PASS all binary initial segments of sizes 1 through 21.")
    v=(4,6,6,6,6)
    assert sum(v)==28 and all(F(16-e)+e+F(e)>=28 for e in v)
    assert not possible(16,v)
    print("REJECT (4,6,6,6,6) as binary frequencies at size 16 despite scalar slice inequalities.")

if __name__=='__main__':main()
