#!/usr/bin/env python3
"""Offline exact controls for 8D20, Python 3.10+. No data files or network.
The local error example enforces only the two indicator equations.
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
    for n in range(8,21):
        v=[[n*int((a+i)%n==b)-1 for a in range(n) for b in range(n)]
           for i in range(8)]
        gram=[[Q(sum(x*y for x,y in zip(u,w)),n*n) for w in v] for u in v]
        check(gram==[[n*(i==j)-1 for j in range(8)] for i in range(8)],'Gram identity')
        check(rank(gram)==(7 if n==8 else 8),'Gram rank')
    print('PASS centered cyclic Gram n=8..20, rank 7 at n=8, rank 8 otherwise.')
    reject((-2)**2<=0**2,'square the negative lower bound -2 when the trace is 0')
    for b in range(-19,20):
        p=max(0,b)**2
        check(p>=(8*b-15 if b%2 else 6*b-8),'parity bound')
    # Share one loss budget at R=16, S=45. All three e are <=8,
    # so D(16-e,e)=F(e) by the single part and superadditivity.
    F=lambda n:sum(i.bit_count() for i in range(n))
    cost=lambda e:F(16)-e-F(16-e)-F(e)+max(0,e-45//8)
    check([cost(e) for e in (1,7,8)]==[3,5,3],'shared loss')
    reject(cost(7)<=3,'R=16 S=45 e=7 uses 3+2 units of the same budget')
    print('PASS R=16 S=45 e=1 and e=8 each cost 3. Parity and sign checks pass.')

def partitions(n,least=2):
    if n==0:
        yield ()
    for j in range(least,n+1):
        for tail in partitions(n-j,j):
            yield (j,)+tail

def cycles():
    types=list(partitions(20))
    check(len(set(types))==len(types),'duplicate type')
    # Independently count all partitions without singleton cycles.
    a=[1]+[0]*20
    for j in range(2,21):
        for i in range(j,21):
            a[i]+=a[i-j]
    check(len(types)==a[20],'cycle count')
    kept=[]
    for t in types:
        # Realize one permutation of this cycle type and verify rank(I-P).
        perm=[]
        for j in t:
            start=len(perm)
            perm.extend(range(start+1,start+j))
            perm.append(start)
        check(sorted(perm)==list(range(20)) and all(i!=j for i,j in enumerate(perm)),'derangement')
        r=rank([[int(i==j)-int(perm[i]==j) for j in range(20)] for i in range(20)])
        check(r==20-len(t),'cycle rank')
        if r<=13:
            kept.append(t)
            check(2 in t,'missing forced transposition')
    check((2,)+(3,)*6 in kept,'endpoint rank 13')
    print('PASS cycle types without fixed points:',len(types),
          'rank <=13:',len(kept),'all have a two-cycle.')
    reject(all(2 in t for t in types if len(t)>=6),
           'rank <=14 still forces a two-cycle (3,3,3,3,4,4 is a counterexample)')

def block():
    # For an outside column (or row), m is its number of entries in two rows
    # (or columns). Enumerate all possible histograms, no joint realizability assumed.
    hist=[h for h in product(range(19),repeat=3) if sum(h)==18 and h[1]+2*h[2]==12]
    check(len(hist)==7 and (6,12,0) in hist,'strip histograms')
    f=lambda m:Q(4-7*m,16)**2
    strip=lambda h:sum(c*f(m) for m,c in enumerate(h))/2
    inner=Q(3,8)**2
    local=[inner+strip(h)+strip(k) for h,k in product(hist,repeat=2)]
    global_max=19-Q(42*42,96)
    check(global_max==Q(5,8) and inner==Q(9,64),'global and shared')
    check(min(map(strip,hist))==Q(51,128),'strip')
    check(len(local)==49 and min(local)==Q(15,16) and local.count(min(local))==1,'local')
    check(min(local)-global_max==Q(5,16),'strict gap')
    print('PASS 7 x 7 = 49 strip-histogram pairs. Minimum',min(local),
          'global upper',global_max,'gap',min(local)-global_max)
    one=inner+min(map(strip,hist))
    fractional=inner+18*f(Q(12,18))
    check(one==Q(69,128) and fractional==Q(11,64),'relaxations')
    reject(one>global_max,'one-sided minimum 69/128 suffices')
    reject(fractional>global_max,'fractional strip mean 2/3 suffices (relaxed value 11/64)')

    # Sharpness for the two indicator equations alone. U0 has no assumed
    # orthogonality, fixed constant vector, prescribed trace, or matching ranks.
    shifts=(0,10,1,2,3,4,5,6)
    C=D=(0,10)
    idx=range(20)
    M=[[int((j-i)%20 in shifts) for j in idx] for i in idx]
    check(all(M[i][j]==1 for i in D for j in C),'shared block')
    A=[[Q(7*x-2,16) for x in row] for row in M]
    E=[[Q(0) for j in idx] for i in idx]
    for i in D:
        for j in C:
            E[i][j]=Q(3,16)
    for j in idx:
        if j not in C:
            for i in D:
                E[i][j]=-sum(A[h][j] for h in D)/2
    for i in idx:
        if i not in D:
            for j in C:
                E[i][j]=-sum(A[i][h] for h in C)/2
    U=[[A[i][j]+E[i][j] for j in idx] for i in idx]
    check(all(sum(U[i][j] for i in D)==int(j in C) for j in idx),'transpose indicator')
    check(all(sum(U[i][j] for j in C)==int(i in D) for i in idx),'indicator')
    check(sum(x*x for row in E for x in row)==min(local),'local equality')
    check(any(sum(row)!=1 for row in U),'constant vector test')
    print('PASS shifts 0,10,1..6 and C=D={0,10}: indicator-only error 15/16.')
    reject(all(sum(x*x for x in row)==1 for row in U),
           'indicator-only example is orthogonal (also fails to fix the ones vector)')

def graphs():
    # All labelled graphs on five bit labels. A triangle in the graph may
    # or may not be included in the lower ideal, so use only its upper bound.
    vertices=range(5)
    edges=list(combinations(vertices,2))
    triples=list(combinations(vertices,3))
    kept=0
    counts={4:0,5:0}
    for mask in range(1<<len(edges)):
        g={edge for i,edge in enumerate(edges) if (mask>>i)&1}
        p=len(g)
        triangles=[face for face in triples if all(e in g for e in combinations(face,2))]
        t=len(triangles)
        check(3*t<=comb(p,2),'two graph edges determine at most one triangle')
        if p==8:
            a,b=set(edges)-g
            adjacent=bool(set(a)&set(b))
            check(t==(5 if adjacent else 4),'missing-edge type')
            counts[t]+=1
        if p>8:
            continue
        check(t<=5,'triangle maximum')
        q=18-5-p
        if q>t:
            continue
        kept+=1
        check(p==8 and q==t==5 and 5+2*p+3*q==36,'candidate shape')
        universal=[v for v in vertices if sum(v in e for e in g)==4]
        check(len(universal)==2 and all(1+4+sum(v in f for f in triangles)==9
                                      for v in universal),'bit frequencies')
    check(counts=={4:15,5:30} and kept==30,'labelled graph census')
    print('PASS all 1024 labelled graphs. Of 45 eight-edge graphs, 15 have four triangles,')
    print('     30 have five and each has two universal vertices of bit frequency nine.')
    reject(any(m<=comb(18-2*m,2)//3 for m in range(6,10)),
           'six or more bit labels with q >= m and p <= 18-2m can pass the edge-pair bound')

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
    C=1<<36
    bound=max(comb(h,j) for h in range(39) for j in range(h+1))
    check(bound==comb(38,19)==35345263800 and bound<C,'coefficient bound')
    hi=0
    for j in range(5):
        step=20**j
        check(step==hi+1,'disjoint consecutive digit intervals')
        hi+=19*step
    check(hi==20**5-1,'radix coverage')
    exps=[36*20**j for j in range(5)]
    check(exps==[36,720,14400,288000,5760000],'exponents')
    check(all(C**(20**j)==1<<e for j,e in enumerate(exps)),'integer rows')
    print('PASS coefficient bound',bound,'<',C,'; 20^5 distinct exponent words.')
    print('PASS integer row exponents:',*exps)
    old=[153*20**j for j in range(5)]
    check(old==[153,3060,61200,1224000,24480000] and 2**153>bound,'old base')
    check(all((2**153)**(20**j)==1<<e for j,e in enumerate(old)),'old integer rows')
    print('PASS retained integer row exponents:',*old)
    reject(20*20**0!=20**1,'radix 20 separates degrees through 20 (u4^20=u5)')
    reject(19*19**0!=19**1,'radix 19 separates degrees through 19')
    # If coefficients of magnitude C were allowed, u4-C would vanish.
    u4=C**(20**0)
    reject(u4-C!=0,'permitting an absolute coefficient equal to the base is safe')

if __name__=='__main__':
    basic()
    cycles()
    block()
    graphs()
    specialization()
    print('PASS all 8D20 offline controls. No formal verification claimed.')
