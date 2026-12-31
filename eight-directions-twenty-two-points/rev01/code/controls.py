#!/usr/bin/env python3
"""Offline exact controls for 8D22, Python 3.10+. No data files or network.
Includes positive inputs and counterexamples to stronger numerical shortcuts.
Small exact examples and finite checks do not certify the general theorem.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def check(flag, why):
    if not flag:
        raise AssertionError(why)

def reject(flag, why):
    check(not flag, 'negative control accepted: '+why)
    print('REJECT', why)

def rank(matrix):
    a=[list(map(Q,row)) for row in matrix]
    if not a:
        return 0
    k=0
    for j in range(len(a[0])):
        h=next((i for i in range(k,len(a)) if a[i][j]),None)
        if h is None:
            continue
        a[k],a[h]=a[h],a[k]
        for i in range(k+1,len(a)):
            if a[i][j]:
                f=a[i][j]/a[k][j]
                a[i]=[u-f*v for u,v in zip(a[i],a[k])]
        k+=1
    return k

def basic():
    # Centered cyclic permutation matrices, scaled by n to avoid round-off.
    for n in range(8,23):
        v=[[n*int((a+i)%n==b)-1 for a in range(n) for b in range(n)]
           for i in range(8)]
        gram=[[Q(sum(x*y for x,y in zip(u,w)),n*n) for w in v] for u in v]
        check(gram==[[n*(i==j)-1 for j in range(8)] for i in range(8)],'Gram identity')
        check(rank(gram)==(7 if n==8 else 8),'Gram rank')
    print('PASS centered cyclic Gram n=8..22, rank 7 at n=8, rank 8 otherwise.')
    reject((-2)**2<=0**2,'square the negative lower bound -2 when the trace is 0')
    for b in range(-21,22):
        p=max(0,b)**2
        check(p>=(12*b-35 if b%2 else 10*b-24),'parity bound')
def toy(pattern,slopes):
    n=len(pattern[0])
    check(len(pattern)==8 and len(slopes)==6 and slopes[0]==1,'toy chart')
    check(all(sorted(p)==list(range(n)) for p in pattern),'toy permutations')
    full=[]
    reduced=[]
    dropped=[]
    for i,(a,b) in enumerate([(1,0),(0,1)]+[(1,u) for u in slopes]):
        rows=[]
        for j,h in enumerate(pattern[i]):
            row=[0]*(4*n)
            row[2*j]=a
            row[2*j+1]=b
            row[2*n+2*h]=-a
            row[2*n+2*h+1]=-b
            full.append(row)
            if i>=2:
                v=[0]*(2*n)
                v[pattern[0][j]]+=1
                v[h]-=1
                v[n+pattern[1][j]]+=b
                v[n+h]-=b
                rows.append(v)
        if i>=2:
            check(all(sum(col)==0 for col in zip(*rows)),'dependent row')
            reduced.extend(rows)
            dropped.extend(rows[:-1])
    k=rank(full)
    h=rank(dropped)
    check(0<=h<=2*n-2 and k==2*n+h and h==rank(reduced),'rank preservation')
    return h

def specialization():
    # Include constant, coincident and rational parameters in the algebraic
    # checks. They are not claims of injectivity of those schedules.
    generic=(1,2,3,5,7,11)
    check(toy(((0,),)*8,generic)==0,'empty minor')
    ranks=[toy(p,generic) for p in product(((0,1),(1,0)),repeat=8)]
    check(len(ranks)==256 and set(ranks)=={0,1,2},'two-label range')
    count=257
    for n in (3,4,5):
        for multiplier in (0,1,2):
            p=tuple(tuple(((-1)**i*j+multiplier*i)%n for j in range(n)) for i in range(8))
            for slopes in (generic,(1,0,1,1,0,1),(1,Q(-1,2),Q(2,3),3,4,5)):
                toy(p,slopes)
                count+=1
    print('PASS exact ranks of full, axis-eliminated and row-deleted matrices:',
          count,'toy patterns/schedules, n=1..5.')
    C=2**37
    cap=max(comb(h,j) for h in range(43) for j in range(h+1))
    check(cap==538257874440,'total summands')
    reject(C>cap,'crude total bound already suffices for 2^37')
    # DP for maximum of individual multidegree coefficient bounds.
    best={0:1}
    for _ in range(6):
        nxt={}
        for h,v in best.items():
            for a in range(min(42-h,21)+1):
                nxt[h+a]=max(nxt.get(h+a,0),v*max(comb(a,b) for b in range(a+1)))
        best=nxt
    check(len(best)==43 and max(best.values())==comb(21,10)**2==124408576656<C,'blocks')
    check(2**19*comb(11,5)**2==111906127872<max(best.values()),'three blocks')
    print('PASS max block products by minor size 0..42:',*(best[i] for i in range(43)))
    hi=0
    for j in range(5):
        check(22**j==hi+1,'consecutive intervals')
        hi+=21*22**j
    check(hi==22**5-1,'radix')
    exps=(37,814,17908,393976,8667472)
    check(all(C**(22**j)==(1<<x) for j,x in enumerate(exps)),'rows')
    print("PASS multidegree bound",max(best.values()),"<",C,"and",22**5,"exponent words.")
    print("PASS actual row exponents",*exps)
    reject(C**21!=C**(21**1),"old radix separates all words with digits 0 through 21")
    reject(C-C!=0,"absolute coefficient equal to base is always safe")
def geometry():
    for n in [4,5]:
        def matching_rank(t):
            rows=[]
            for j,b in enumerate(t):
                for i in range(0,2*n,2):
                    p=(2*j+1-i)%(2*n)
                    v=[0]*(4*n)
                    v[2*i:2*i+2]=[1,b]
                    v[2*p:2*p+2]=[-1,-b]
                    rows.append(v)
            return rank(rows)
        check(matching_rank([0,0,1,1])==4*n-2,'two connected pairs')
        reject(matching_rank([0,0,0,0])==4*n-2,'one repeated slope already forces coincidence n='+str(n))
        print('PASS four consecutive reflections,',2*n,'labels, rank',4*n-2)
    # Integer exponential matrices, with nodes 2^j and heights h.
    for b in range(1,5):
        X=[[2**(j*h) for h in range(b)] for j in range(b)]
        check(rank(X)==b,'exponential rank')
        if b>1:
            X[0]=X[-1]
            check(rank(X)<b,'distinct projections required')
    print('PASS layer matrices and repeated-projection control.')
    # At a rational specialization avoiding all nodes the two relations give a uniform rank-two matrix.
    z=[-4,-1,0,2,3,5,7,9];t=6
    M=[[(x-t),(x-t)*x] for x in z]
    check(all(rank([M[i],M[j]])==2 for i,j in combinations(range(8),2)),'28 deletions')
    reject(rank([[0,0],M[1]])==2,'specialization t=z_i can replace the indeterminate')
    print('PASS all 28 omitted pairs on a separated sample.')
    # 256 points in 3D from dyadic subset weights, all distinct in the 2nd coordinate.
    # Symbolically the slopes can be independent. Numbers here are one exact specialization.
    a=[(-x,1,x*x) for x in z]
    check(rank(a)==3,'third dimension')
    v=[tuple(sum((1<<i)*a[i][j] for i in range(8) if m>>i&1) for j in range(3)) for m in range(256)]
    check(len({y for x,y,z0 in v})==256,'injective')
    for m,w in enumerate(v):
        for i in range(8):
            h=m^(1<<i)
            check(h.bit_count()%2!=m.bit_count()%2,'sign')
            check(tuple(v[h][j]-w[j] for j in range(3))==tuple((h-m)*x for x in a[i]),'direction')
    print('PASS signed subset construction, 128 per side, genuine third coordinate.')
    reject(rank(a)==2,'the three-dimensional obstruction is independent of support size')

if __name__=='__main__':
    basic()
    specialization()
    geometry()

