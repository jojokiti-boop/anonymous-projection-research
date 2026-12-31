"""Integer certificates. No floating point, external library or network."""
from math import comb, factorial
from pathlib import Path
import json
OUT=Path(__file__).resolve().parents[1]/"certificates"/"bands.json"
def floorB(k,m):
    l,u=0,1<<(m//k+1)
    while u-l>1:
        t=(l+u)//2
        if t**k <= 1<<m:l=t
        else:u=t
    return l
def small(k,N):
    d=k-1
    m=(N**k-1).bit_length()-1
    g=[1]
    for _ in range(k):
        ng=[0]*(len(g)+N-1)
        for i,v in enumerate(g):
            for j in range(N):ng[i+j]+=v
        g=ng
    L=max(k*m,d*(len(g)-1))
    P=[0]*(L+1)
    for i in range(m+1): P[i*k]+=N**k*comb(m,i)
    for i,v in enumerate(g): P[i*d]-=v<<m
    b=[sum(P[j]*comb(i,j)*factorial(j)*factorial(L-j) for j in range(i+1)) for i in range(L+1)]
    def split(c,t,e):
        if min(c)>=0 and max(c)>0 and (t==0 or c[0]>0) and (t+1==2**e or c[-1]>0):
            return [[t,e]]
        assert e<100
        left,right=[],[]
        for j in range(L+1):
            left.append(c[0]<<(L-j));right.append(c[-1]<<(L-j))
            c=[x+y for x,y in zip(c,c[1:])]
        if left[-1]<=0:raise ValueError([2*t+1,e+1])
        return split(left,2*t,e+1)+split(right[::-1],2*t+1,e+1)
    try:return [m,N,"negative",split(b,0,0)]
    except ValueError as ex:return [m,N,"positive",ex.args[0]]
def A(k,m,t,b):
    return (k-1)*b**k-m*t*b**(k-1)+(m+k-1)*t**k

def classify(k,m,N):
    d=k-1
    for e in (10,18,30,46,64,96,128,180,256):
        l,u=0,1<<e
        b=u
        while u-l>1:
            t=(l+u)//2
            if 2*t**d<=b**d and A(k,m,t,b)>0:l=t
            else:u=t
        assert 2*u**d<=b**d and A(k,m,u,b)<=0
        H=(2*b**k)**m
        D=N**k*(b**k+l**k)**m
        if H*b**(d*k) < D*(b**d-u**d)**k:
            return [m,N,0,l,e]
        for r in (2,3,4,5,8,12,16,32):
            if r>N:continue
            num=(b**(d*r)-l**(d*r))//(b**d-l**d)
            if H*num**k >= D*b**(d*(r-1)*k):return [m,N,r,l,e]
    raise ValueError((k,m,N))
def first(k):
    sm=[small(k,N) for N in range(2,16,2)]
    bands=[]
    for m in range(4*k-1,2000):
        N=max(16,2*(floorB(k,m)//2+1))
        if N**k>1<<(m+1):continue
        bands.append(classify(k,m,N))
        if bands[-1][2]:
            end=N+2
            while end**k<=1<<(m+1):
                bands.append(classify(k,m,end))
                if not bands[-1][2]:break
                end+=2
            print('k',k,'small successes (n,m)',[(r[1]//2,r[0]) for r in sm if r[2]=='positive'],
                'first n>=8',N//2,'..',end//2-1,'m',m,'certificates',bands[-2:],flush=True)
            return dict(small=sm,bands=bands)
    raise ValueError(k)

def der(k,m,N,l,b):
    d=k-1
    return A(k,m,l,b)*(b**(d*N)-l**(d*N))-d*N*l**(d*(N-1))*(b**d-l**d)*(b**k+l**k)
def isolate(k,m,N,e=64):
    b=1<<e
    l,u=0,b
    while u-l>1:
        t=(l+u)//2
        if 2*t**(k-1)<=b**(k-1) and der(k,m,N,t,b)>0:l=t
        else:u=t
    assert der(k,m,N,l,b)>0>=der(k,m,N,u,b)
    print('finite optimum',k,m,N,l,u,'denominator',b)
    return [k,m,N,l,e]
if __name__=="__main__":
    OUT.write_text(json.dumps(dict(search={k:first(k) for k in range(2,11)},optima=[
       isolate(2,9,24),isolate(3,28,646),isolate(4,53,9742)]),separators=(',',':'))+'\n')
