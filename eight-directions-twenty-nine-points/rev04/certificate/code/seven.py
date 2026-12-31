"""No cancelled five-direction ambiguity at size seven. Python 3.10+."""
from itertools import permutations
from math import isqrt
if not __debug__:raise SystemExit('disable optimization')
def full(P,z=(1,7,29),p=1009):
    n=len(P[0])
    # Two axis observations eliminate positive coordinates, then kill translations.
    piv={}
    for row,t in zip(P[2:],z):
        for i,k in enumerate(row):
            vec=[0]*(2*n)
            vec[P[0][i]]=1
            vec[n+P[1][i]]=t
            vec[k]=-1
            vec[n+k]=-t
            vec[0]=vec[n]=0
            for j,x in enumerate(vec):
                if not x:continue
                if j not in piv:
                    v=pow(x,-1,p)
                    piv[j]=[(w*v)%p for w in vec]
                    if len(piv)==2*n-2:return True
                    break
                vec[:]=[(w-x*y)%p for w,y in zip(vec,piv[j])]
                # list updated in place, so the iterator sees the pivot elimination
    return False

def compatible(P):
    n=len(P[0])
    for i in range(n):
        if len({p[i] for p in P})!=len(P):return False
    return True

def solve(cycles):
    q=[]
    for c in cycles:
        a=len(q)
        q.extend([*range(a+1,a+c),a])
    n=len(q)
    M=[p for p in permutations(range(n)) if compatible((p,range(n),q))]
    mask=[[0]*n for _ in range(n)]
    for j,p in enumerate(M):
        for i,k in enumerate(p): mask[i][k]|=1<<j
    avoid=[]
    for p in M:
        b=0
        for i,k in enumerate(p): b|=mask[i][k]
        avoid.append(~b)
    def extend(P,I):
        if len(P)==5:
            assert compatible(P)
            yield P
            return
        X=I&mask[0][len(P)+2]
        while X:
            y=X&-X
            j=y.bit_length()-1
            X^=y
            yield from extend(P+[M[j]],I&avoid[j])
    count=0
    for P in extend([], (1<<len(M))-1):
        assert full(P),P
        if count==0:
            assert not full(P,(0,0,0)),P
        count+=1
    print(cycles,len(M),count,flush=True)
    return count
if __name__=='__main__':
    assert all(1009%j for j in range(2,isqrt(1009)+1))
    total=sum(map(solve,[(7,),(5,2),(4,3),(3,2,2)]))
    print('PASS all',total,'full rank. REJECT using one repeated specialization.')
# Generic six-site shape can be tested at one specialization with 1-dimensional kernel.
from math import gcd
from collections import Counter
from itertools import combinations
A=[(-225,23),(225,-35),(-181,35),(181,21),(167,-21),(-167,-23)]
B=[(-u,-v) for u,v in A]
def hist(L,X,Y):return Counter(X*u+Y*v for u,v in L)
D=[(1,0),(0,1),(1,1),(1,7),(1,29)]
assert len(set(A+B))==12
assert all(hist(A,X,Y)==hist(B,X,Y) and len(hist(A,X,Y))==6 for X,Y in D)
def slope(p,q):
 x,y=p[0]-q[0],p[1]-q[1]
 g=gcd(x,y)*(-1 if (x or y)<0 else 1)
 return y//g,-x//g
assert Counter(Counter(slope(p,q) for p,q in combinations(A+B,2)).values())=={6:5,2:15,1:6}
# Check specialization rank by explicit equations on centered antisymmetric sites.
M=[]
for X,Y in D:
 for i,(x,y) in enumerate(A):
  j=next(k for k,(u,v) in enumerate(B) if X*u+Y*v==X*x+Y*y)
  M.append([c*(int(l==i)+int(l==j)) for l in range(6) for c in (X,Y)])
from fractions import Fraction
def rank(M):
 M=[list(map(Fraction,r)) for r in M]
 b={}
 for r in M:
  for j,m in sorted(b.items()):r=[a-r[j]*c for a,c in zip(r,m)]
  if any(r):
   j=next(k for k,v in enumerate(r) if v)
   b[j]=[v/r[j] for v in r]
 return len(b)
assert rank(M)==11
print('PASS signed six-site specialization, kernel dimension one, chord classes 5*6 + 15*2 + 6.')
