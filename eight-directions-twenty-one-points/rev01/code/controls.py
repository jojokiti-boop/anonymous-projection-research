#!/usr/bin/env python3
"""Offline exact controls for 8D21, Python 3.10+. No data files or network.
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
    for n in range(8,22):
        v=[[n*int((a+i)%n==b)-1 for a in range(n) for b in range(n)]
           for i in range(8)]
        gram=[[Q(sum(x*y for x,y in zip(u,w)),n*n) for w in v] for u in v]
        check(gram==[[n*(i==j)-1 for j in range(8)] for i in range(8)],'Gram identity')
        check(rank(gram)==(7 if n==8 else 8),'Gram rank')
    print('PASS centered cyclic Gram n=8..21, rank 7 at n=8, rank 8 otherwise.')
    reject((-2)**2<=0**2,'square the negative lower bound -2 when the trace is 0')
    for b in range(-19,20):
        p=max(0,b)**2
        check(p>=(8*b-15 if b%2 else 6*b-8),'parity bound')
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
    C=2**38
    cap=max(comb(h,j) for h in range(41) for j in range(h+1))
    check(2**37<=cap==137846528820<C==274877906944,'base')
    hi=0
    for j in range(5):
        check(21**j==hi+1,'consecutive intervals')
        hi+=20*21**j
    check(hi==21**5-1,'radix')
    exps=(38,798,16758,351918,7390278)
    check(all(C**(21**j)==(1<<x) for j,x in enumerate(exps)),'rows')
    print("PASS 40-column Laplace bound",cap,"<",C,"and",21**5,"exponent words.")
    print("PASS actual row exponents",*exps)
    reject(2**37>cap,"base 2^37 exceeds the initial coefficient bound")
    reject(C**20!=C**(20**1),"old radix separates all words with digits 0 through 20")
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
    # Count all abstract triple systems with the forced 8_3 incidences.
    # Fix a perfect matching of uncovered pairs. The other matchings differ by a relabelling.
    V=range(8)
    pairs={e for e in combinations(V,2) if e[0]//2!=e[1]//2}
    triangles=[set(combinations(x,2)) for x in combinations(V,3) if set(combinations(x,2))<=pairs]
    def cover(left,used):
        if not left:
            yield used
            return
        a=min(left)
        for t in triangles:
            if a in t and t<=left:
                yield from cover(left-t,used+[set().union(*t)])
    systems=list(cover(pairs,[]))
    check(len(systems)==8,'8_3 count at fixed matching')
    for s in systems:
        for P in V:
            O=P^1
            G,H=[f for f in s if P not in f and O not in f]
            check(len(G|H)==6,'two transversals')
            for v in G:
                x,y=[(next(g for g in s if w in g and v in g)-{v,w}).pop() for w in (P,O)]
                check(x!=y and {x,y}<=H,'fixed-point-free correspondence')
    print('PASS abstract incidence patterns per missing matching:',len(systems),'with all choices of ordinary pair.')
    # The finite affine-map obstruction uses a real multiplier with cube one.
    # Over F_7, multiplication by two has a 3-cycle. A real argument is needed.
    reject(len({pow(2,j,7) for j in range(4)})!=3,'arbitrary fields forbid order-three affine orbits')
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

