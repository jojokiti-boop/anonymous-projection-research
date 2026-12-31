"""Three exact controls for the deformation, the specialization minor and counts."""
from fractions import Fraction as Q
from itertools import product
import json

def check(x,msg):
    if not x: raise AssertionError(msg)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def deformation():
    s=[0,1,3]
    V=[(1,t,t*t) for t in s]
    Z=[(2,3,5),(7,11,13),(17,19,23)]
    def v(i,u):
        x,y,z=u
        return (y-z,-x,x) if i==0 else (-y,x,0)
    orders=[0,2,5]
    B=list(product([0,1],repeat=3))
    zero=(0,0,0)
    msgs={}
    for b in B:
        f=[zero]*7
        for i,beta in enumerate(b):
            if beta:
                f[orders[i]]=v(i,V[i]); f[orders[i]+1]=v(i,Z[i])
        msgs[b]=f
    def obs(i,b):
        p=[zero]+msgs[b]+[zero]
        return tuple(dot(V[i],a)+dot(Z[i],q) for a,q in zip(p[1:],p))
    charges=[[j for j,x in enumerate(V) if dot(x,v(i,V[i]))==0] for i in range(3)]
    check(charges==[[0,1],[1],[2]],'extra sibling incidence missing')
    pairs=[]
    for b in B:
        for i in range(3):
            mate=[c for c in B if c!=b and obs(i,b)==obs(i,c)]
            check(len(mate)==1,'fiber changed')
            c=mate[0]
            j=next(j for j in range(7) if msgs[b][j]!=msgs[c][j])
            check(j==orders[i] and i in charges[orders.index(j)],'first split uncovered')
            check(dot(V[i],msgs[b][j])==dot(V[i],msgs[c][j]),'leading row mismatch')
            pairs.append([b,i,c,j])
    check(len(set(sum(charges,[])))==3 and sum(map(len,charges))==4,'path count')
    # Testing the next coefficient in isolation loses the mixed term.
    check(dot(V[0],v(0,Z[0]))!=0 and dot(V[0],v(0,Z[0]))+dot(Z[0],v(0,V[0]))==0,'later order')
    return dict(nodes=s,perturbations=Z,orders=orders,charges=charges,first_splits=pairs,
                later_coefficient_wrong=dot(V[0],v(0,Z[0])),mixed_term=dot(Z[0],v(0,V[0])),
                path_mass_cubed=Q(8**3,2**4),actual_mass_cubed=Q(8**3,2**3))

def pivots(A):
    a=[list(map(Q,r)) for r in A]
    labels=list(range(len(a))); out=[]; minor=Q(1); d=0
    for j in range(len(a[0])):
        u=next((l for l in range(d,len(a)) if a[l][j]),None)
        if u is None: continue
        a[u],a[d]=a[d],a[u]
        labels[u],labels[d]=labels[d],labels[u]
        out.append([labels[d],j])
        val=a[d][j]; minor*=val
        for l in range(d+1,len(a)):
            if a[l][j]:
                f=a[l][j]/val
                for h in range(j,len(a[l])): a[l][h]-=f*a[d][h]
        d+=1
    return d,out,minor

def polygon():
    # For each axis, label j and 2r-j-1 mod 16 form one pair.
    eq=[(r,j,c) for r in range(8) for j in range(16)
        for c in [(2*r-1-j)%16] if j<c]
    def A(rows):
        return [[((v==j)-(v==c))*x for v in range(16) for x in rows[r]] for r,j,c in eq]
    nodes=[0,1,3,7,12,20,31,45]
    M=A([(1,x) for x in nodes])
    rank,piv,minor=pivots(M)
    check(rank==30 and minor!=0,'generic minor')
    # normalize after rotating the axes to angles r*pi/8. Represent a+b*sqrt(2)
    # by the matrix [[a,2*b],[b,a]], then divide the rational rank by two.
    axes=[(1,0,0,0),(1,0,-1,1),(1,0,1,0),(1,0,1,1),
          (0,0,1,0),(1,0,-1,-1),(1,0,-1,0),(1,0,1,-1)]
    B=[]
    for row in A(axes):
        B.append([x if j%2==0 else 2*x for j,x in enumerate(row)])
        B.append([row[j^1] for j in range(len(row))])
    r=pivots(B)[0]
    check(r%2==0 and r<60,'special did not lose rank')
    return dict(shape=[len(M),len(M[0])],nodes=nodes,equations=eq,pivots_in_minor_order=piv,
                determinant=minor,rank_generic=rank,rank_special=r//2,special_axes=axes)

def uniform():
    tested=valid=0
    from itertools import combinations_with_replacement
    tight={}
    for k in range(2,5):
        for n in range(2,9):
            for p in combinations_with_replacement(range(0,8),n):
                if p[0]!=0 or p[1]>=k: continue
                tested+=1
                def U(x): return sum(b for b in p if b<=x)
                D=min((U(x)+U(x+k))//sum(b<=x for b in p) for x in range(8))
                check((D+1)*2**D<=D*n**k+1 and n**k>2**D,'uniform theorem')
                valid+=int(D>0)
                if D>0 and (D+1)*2**D==D*n**k+1: tight.setdefault(str((k,n)),p)
    for k in range(2,6):
        for D in range(1,9):
            # Without the second seed the generating polynomial (1+x^k)^D
            # has Rec(k,D*k), count 2^D, and no strictly larger cardinality.
            from math import comb
            p=[i*k for i in range(D+1) for _ in range(comb(D,i))]
            check(len(p)==2**D and p[1]==k,'saturated mass')
            check(all(U(x)+U(x+k)==D*k*sum(b<=x for b in p) for x in range(k*D+1)),'saturation')
    return dict(profiles=tested,positive_D=valid,sharp_examples=tight,saturated_controls=32)

def improvements():
    # No logarithm rounding. Set a=(k-1)/m and test K >= (1+a^d)/(1+a^k)^(m/k).
    out=[]
    for k in range(2,9):
        found=0
        for n in range(2,20001):
            N=2*n; q=(N**k-1).bit_length(); m=q-1
            if m<k: continue
            a=Q(k-1,m)
            if (1+a**(k-1))**k * 2**m > N**k*(1+a**k)**m:
                out.append(dict(k=k,n=n,m=m,ceiling=q,t=a,
                                ratio_kth_powers=(1+a**(k-1))**k * 2**m / (N**k*(1+a**k)**m)))
                found+=1
                if found==3: break
    check(any(d['n']==23 and d['k']==2 for d in out),'missing k=2 improvement')
    return out

if __name__=='__main__':
    result=dict(deformation=deformation(),specialization=polygon(),uniform=uniform(),improvements=improvements())
    print(json.dumps(result,indent=2,default=str,sort_keys=True))
