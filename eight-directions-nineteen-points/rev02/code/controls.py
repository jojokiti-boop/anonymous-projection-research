#!/usr/bin/env python3
"""Algebraic controls and deliberate corruptions. Does not modify the delivered data."""
from fractions import Fraction as Q
from audit import (require, F, freq, validate_frequency, validate_rank_table,
                   verify_files, floor_sum, positive_sq, trace_ok, weighted, BASE)

def reject(label,fn):
    try: fn()
    except AssertionError:
        print("REJECT",label)
        return
    raise AssertionError("negative control passed: "+label)

def rank(rows):
    a=[list(map(Q,v)) for v in rows]
    k=0
    for col in range(len(a[0])):
        p=next((i for i in range(k,len(a)) if a[i][col]),None)
        if p is None: continue
        a[k],a[p]=a[p],a[k]
        pivot=a[k][col]
        a[k]=[x/pivot for x in a[k]]
        for j in range(len(a)):
            if j!=k and a[j][col]:
                m=a[j][col]
                a[j]=[x-m*y for x,y in zip(a[j],a[k])]
        k+=1
    return k

def jets():
    # Specialized evaluations test nonzero minors. The field argument is in the paper.
    a,b,c,d=2,3,5,11
    def poly(t):
        return [[(b-c)*(t-a),(c-a)*(t-b),t-d],
                [c-b,b-t,0],[t-a,a-c,0],[a-t,t-b,0],[0,0,-1]]
    for q in (3,4):
        def at(t): return [x[:q-1] for x in poly(t)[:q+1]]
        w=[[1,0,0],[0,1,0],[1,1,0],[0,0,1]]
        for i,z in enumerate([a,b,c,d][:q]):
            evaluations=[sum(u*v for u,v in zip(row,w[i])) for row in at(z)]
            require([j for j,v in enumerate(evaluations) if v]==[i+1],"jet isolation")
        coeff=[l+r for l,r in zip(at(0),at(1))] # two samples determine each affine entry
        require(rank(coeff)==q+1 and rank(at(13))==q-1,"jet ranks")
        print(f"PASS q={q}: rank over coefficient vectors {q+1}, at t=13 rank {q-1}.")
        if q==3:
            reject("three witnesses always force two active derivatives",
                   lambda: require(rank(at(13))>=3,"two-dimensional ambient"))
    # For q=3 the upper bound 2 holds identically by ambient dimension.

def ideal(n):
    # The binary initial segment is downward closed under deleting any one bit.
    return {tuple((i>>j)&1 for j in range(5)) for i in range(n)}

def inspect(I):
    for v in I:
        for i,h in enumerate(v):
            if h: require(v[:i]+(h-1,)+v[i+1:] in I,"hole")
    es=sorted(sum(v[i]!=0 for v in I) for i in range(len(next(iter(I)))))
    es=[e for e in es if e]
    require(sum(es)<=F(len(I)),"digit bound")
    return es

def ideals():
    for u in range(2,19):
        es=inspect(ideal(u))
        require(sum(es)==F(u) and set(es)<=set(freq(u,u+F(u))),"binary extremal")
    require(inspect(ideal(12))==[4,4,6,6],"size twelve")
    require(inspect(ideal(18))==[2,8,8,8,9],"size eighteen")
    require(inspect({(0,),(1,),(2,),(3,)})==[3],"non-squarefree")
    reject("missing predecessor in lower ideal",lambda:inspect(ideal(12)-{(1,0,0,0,0)}))
    print("PASS binary extremizers 2..18 and nonsquarefree control.")

def gram():
    # Verify actual Gram products of disjoint cyclic matchings at every possible n.
    for n in range(8,20):
        Y=[[(n if (i+k)%n==j else 0)-1 for i in range(n) for j in range(n)] for k in range(8)]
        g=[[Q(sum(x*y for x,y in zip(u,v)),n*n) for v in Y] for u in Y]
        require(g==[[n*int(i==j)-1 for j in range(8)] for i in range(8)],"actual Gram")
        def check(X):
            t=[Q(sum(x*y for x,y in zip(X,v)),n*n) for v in Y]
            norm=Q(sum(x*x for x in X),n*n)
            return 19*norm-sum(a*a for a in t)-sum(t)**2/Q(11)
        # Equality at 19 for X in the span, strictly positive slack at smaller n for this X.
        gap=check(Y[0])
        require(gap>=0 and (gap==0)==(n==19),"sharpness")
        if n==8: require(rank(g)==7,"singular endpoint")
    print("PASS cyclic Gram 8..19, singular at 8, equality at 19.")
    p=[5]*4+[8]*3+[9]
    r=18; s=sum(p); t=8*r-2*s
    require(trace_ok(19,r,s) and p[0]+p[1]>=10 and p[-2]+p[-1]<=18,"coarse example")
    need=sum(positive_sq(r-2*b) for b in p)
    require(need==268,"example sum")
    reject("scalar survivor treated as weighted feasible",lambda:require(11*need+t*t<=11*19*r,"energy"))
    require(8*16+Q(32**2,11)<=19*12,"uniform rank 12 passes vector trace")
    for r,s,gap in [(9,22,Q(47,11)),(17,49,Q(191,55)),(17,50,Q(603,11)),(18,53,Q(334,55))]:
        k,a,L,U=weighted(r,s)
        require(L-U==gap,"gap mismatch")
    reject("squaring negative lower bounds unchanged",lambda:require(positive_sq(-2)==4,"wrong sign"))

def encoding():
    C=1<<153
    require(4**76<C and C%2==0,"sparse bound")
    # Each next digit gives 20 consecutive disjoint intervals of the previous size.
    hi=0
    for i in range(5):
        step=20**i
        require(step==hi+1,"disjoint digits")
        hi+=19*step
    require(hi==20**5-1,"all exponent words")
    # Materialize all five powers exactly, with no decimal truncation.
    exps=[153*20**i for i in range(5)]
    slopes=[C**(20**i) for i in range(5)]
    require(all(z==1<<e for e,z in zip(exps,slopes)),"base powers")
    print("PASS explicit design: 0, infinity, 1, then powers of two with exponents",exps)
    print("PASS 20^5 monomial words via five interval extensions. Largest bit length",slopes[-1].bit_length())
    reject("radix 19 is injective for degree 19",lambda:require(19*19**0!=19**1,"carry"))
    # Polynomial x-C kills the proposed value for the first free variable.
    reject("allow coefficient equal to the evaluation base",lambda:require(C-C!=0,"zero"))

def corrupt():
    for n in (18,19):
        rows=[(r,floor_sum(n,r),r+F(r)) for r in range(5,n)]
        validate_rank_table(rows,n)
        reject(f"lost last rank at {n}",lambda:validate_rank_table(rows[:-1],n))
        for j,(r,l,h) in enumerate(rows):
            bad=rows.copy()
            bad[j]=(r,l+1,h)
            try: validate_rank_table(bad,n)
            except AssertionError: continue
            raise AssertionError("endpoint mutation accepted")
        print("PASS rejected",len(rows),"single-row rank changes at",n)
    reject("lost frequency 9",lambda:validate_frequency((1,8),17,49))
    reject("added frequency 3",lambda:validate_frequency((2,3,8,9,10),18,53))
    data={p.name:p.read_text() for p in (BASE/"data").glob("*.csv")}
    require(len(data)==5,"CSV count")
    for k in sorted(data):
        tmp=data.copy()
        tmp[k]=tmp[k][:-1]+'X'
        reject(k+" one-byte mutation",lambda:verify_files(tmp,data))

if __name__=="__main__":
    jets(); ideals(); gram(); encoding(); corrupt()
    print("PASS controls. No enumeration of all real inputs or matching tuples.")
