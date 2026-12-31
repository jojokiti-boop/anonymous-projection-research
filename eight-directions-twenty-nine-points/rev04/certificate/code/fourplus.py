"""Extension checks to accompany four.py. No third-party dependencies."""
from four import patterns,null,F,Counter
from itertools import permutations,combinations
import math

def matched():
    M=list(patterns(6)); V=[R for R in M if null(R)==3]
    assert len(M)==6552 and Counter(null(R) for R in M)=={0:3132,1:3160,2:252,3:8}
    for R in V:
        assert product_pattern(R)
    print('PASS six-site patterns 6552. Dimensions at most 0,1,2,3 in counts 3132,3160,252,8.')
    print('PASS every case with bound three is a dipole over a three-match hexagon.')

def product_pattern(R):
    # Relabel negatives so the omitted color is the identity.
    # All other matches should be fixed-point-free involutions across one cut.
    for p in R:
        maps=[tuple(p.index(j) for j in q) for q in R if q!=p]
        if not all(f[f[i]]==i for f in maps for i in range(6)):continue
        for S in combinations(range(6),3):
            if all(f[i] not in S for f in maps for i in S):return True
    return False

def solve(P,t):
    n=len(P[0]); piv={}
    for row,r in zip(P[2:],(1,t)):
        for i,k in enumerate(row):
            v=[F(0)]*(2*n)
            v[P[0][i]]=F(1)
            v[n+P[1][i]]=F(r)
            v[k]=-F(1)
            v[n+k]=-F(r)
            v[0]=v[n]=F(0)
            for j in range(len(v)):
                x=v[j]
                if not x:continue
                if j not in piv:
                    piv[j]=[a/x for a in v]
                    break
                v=[a-x*b for a,b in zip(v,piv[j])]
    free=set(range(2*n))-{0,n}-set(piv)
    assert len(free)==1
    w=[F(0)]*(2*n)
    w[free.pop()]=F(1)
    for j in reversed(sorted(piv)):
        w[j]=-sum(a*b for a,b in zip(w,piv[j]))
    return [(w[i],w[n+j]) for i,j in zip(P[0],P[1])] + list(zip(w[:n],w[n:]))

def lengths(P,t,e):
    L=solve(P,t)
    Q=[]; codes=[]
    for u,v in [(1,0),(0,1),(1,1),(1,t)]:
        for sign in (1,-1):
            vals=[e*sign*(u*x+v*y) for x,y in L]
            pair=[i for i,z in enumerate(vals) if z==max(vals)]
            assert len(pair)==2
            D=abs(L[pair[1]][u]-L[pair[0]][u])
            assert D
            Q.append(D)
            codes.append(tuple(sorted(pair,key=lambda i:e*L[i][u])))
    return tuple(x/Q[0] for x in Q),tuple(codes)

def templates():
    T=((1,0,3,4,2),(2,3,4,0,1),(3,4,1,2,0),(4,2,0,1,3))
    def exps(t):
        return {(a,b):F(t)**a*F(t-1)**b for a in range(-3,4) for b in range(-3,4)}
    X={v:k for k,v in exps(7).items()}
    Z={}
    for P in permutations(T):
        for e in [1,-1]:
            ref,code=lengths(P,7,e)
            word=tuple(X[x] for x in ref)
            for t in range(8,20):
                r=tuple(exps(t)[k] for k in word)
                assert (r,code) in [lengths(P,t,s) for s in (e,-e)]
            Z[word]=ref
    assert len(Z)==8
    print('PASS 48 ordered signed choices, eight length templates, Laurent monomials at 13 samples.')
    return list(Z.values())

def compare(Y):
    # k even, k+1 are opposite rays of one prescribed row.
    for i,L in enumerate(Y):
        assert len([k for k in range(0,8,2) if L[k]==L[k+1]])==1
        for M in Y[i+1:]:
            x=[L[k]-L[k+1] for k in range(0,8,2)]
            y=[M[k]-M[k+1] for k in range(0,8,2)]
            if all(a*d==b*c for a,b in zip(x,y) for c,d in zip(x,y)):
                assert all(a*b<=0 for a,b in zip(x,y))
                assert all(L[k]/M[k^1]==L[0]/M[1] for k in range(8))
    print('PASS odd parts nonzero, no two are positive dilates.')
    cnt=0
    for A,B in permutations(Y,2):
        for f in set(b/a for a,b in zip(A,B)):
            d=[b-f*a for a,b in zip(A,B)]
            J=[i for i in range(8) if d[i]]
            if len(J)!=3 or any(i^1 in J for i in J):continue
            if not all(d[i]>0 for i in J):
                assert all(d[i]<0 for i in J)
                continue
            cnt+=1
            for L in Y:
                rem=[i for i in range(8) if not (d[i] or d[i^1])]
                u,v=rem
                if B[u]/L[u]!=B[v]/L[v]:continue
                g=B[u]/L[u]
                q={(g*L[i]-B[i])/d[i] for i in J}
                p={(g*L[i^1]-B[i^1])/d[i] for i in J}
                if len(q)==len(p)==1:
                    assert L in [A,B] and p=={0} and q==({0} if L==B else {-1})
    assert cnt==8
    print('PASS eight positive triangle additions. Only original two templates in the indicated affine span.')
if __name__=='__main__':
    assert __debug__
    matched()
    compare(templates())
