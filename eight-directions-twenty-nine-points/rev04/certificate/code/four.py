"""Four-row five-site octagon. No third-party dependencies."""
from itertools import permutations,combinations
from fractions import Fraction as F
from collections import Counter

def patterns(n,missing=False):
    rows=[[] for _ in range(n)]
    I=tuple(range(n))
    for p in permutations(I):
        if all(p[i]!=i for i in range(n)):
            rows[p[0]].append(p)
    def run(L):
        if len(L)==4:
            yield tuple(L)
            return
        for p in rows[len(L)+int(missing)]:
            if all(all(x!=y for x,y in zip(p,z)) for z in L):
                yield from run(L+[p])
    return run([] if missing else [I])

def null(P,t=7,prime=1009,first=1):
    n=len(P[0]); piv={}
    for row,r in zip(P[2:],(first,t)):
        for i,k in enumerate(row):
            v=[0]*(2*n)
            v[P[0][i]]=1
            v[n+P[1][i]]=r
            v[k]=-1
            v[n+k]=-r
            v[0]=v[n]=0
            for j in range(len(v)):
                x=v[j]%prime
                if not x:continue
                if j not in piv:
                    inv=pow(x,-1,prime)
                    piv[j]=[a*inv%prime for a in v]
                    break
                v=[(a-x*b)%prime for a,b in zip(v,piv[j])]
    return 2*n-2-len(piv)

def conjugates(P):
    n=len(P[0])
    return {tuple(sorted(tuple(g.index(r[x]) for x in g) for r in P))
            for g in permutations(range(n))}
def xy(P,t):
    B=[(0,0),(-t*t+t-1,t),(-t,2*t-1),(-t*(t-1),2*(t-1)),(t-1,t-1)]
    A=[(B[x][0],B[y][1]) for x,y in zip(*P[:2])]
    return A+B
def signs(P,t):
    L=xy(P,t)
    R=set(range(10))
    for row,(u,v) in zip(P,[(1,0),(0,1),(1,1),(1,t)]):
        f=[u*x+v*y for x,y in L]
        assert len(set(f))==5 and all(f[i]==f[5+j] for i,j in enumerate(row))
        R-={j for j,w in enumerate(f) if w==max(f) or w==min(f)}
    return R
def octagon():
    P=((1,0,3,4,2),(2,3,4,0,1),(3,4,1,2,0),(4,2,0,1,3))
    M=set(patterns(5,True)); O=conjugates(P)
    assert len(M)==56 and len(O)==40 and O<=M
    assert null(P)==1
    assert all(null(R)==0 for R in M-O)
    assert any(null(R,0,first=0)>0 for R in M-O)
    for t in (-2,F(-1,2),F(1,3),F(2,3),F(3,2),3):
        assert signs(P,t)==({2,9} if t<0 else {3,7} if t<1 else {4,8})
    print('PASS 56 patterns, 40 in orbit, 16 rejected, six shape intervals. REJECT repeated test row.')
if __name__=='__main__':
    assert __debug__
    octagon()
