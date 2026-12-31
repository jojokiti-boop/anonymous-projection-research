#!/usr/bin/env python3
"""8D20. Offline integer and rational tables. No import from earlier drafts."""
from pathlib import Path
from math import comb, factorial, prod
from fractions import Fraction as Q
from functools import cache
from collections import Counter
import sys,csv,io

root=Path(__file__).resolve().parents[1]
def test(x,msg):
    if not x: raise AssertionError(msg)
def packed(a):return " ".join(map(str,a))
def encode(header,rows):
    buf=io.StringIO()
    f=csv.writer(buf,lineterminator='\n')
    f.writerow(header.split())
    f.writerows(rows)
    return buf.getvalue().encode('ascii')
@cache
def F(n):
    if not n:return 0
    b=n.bit_length()-1
    return (b*2**b)//2+(n-2**b)+F(n-2**b)

@cache
def D(a,t):
    # Unbounded knapsack: allow each part 1..a in turn.
    best=[0]+[-10000]*t
    for p in range(1,min(a,t)+1):
        for j in range(p,t+1):
            best[j]=max(best[j],best[j-p]+F(p))
    return best[t]

def gap(R,e):
    return F(R)-e-F(R-e)-D(R-e,e)
def E(R,B):
    return tuple(e for e in range(1,R) if gap(R,e)<=F(R)-B)
def minimum(N,r):
    return next(s for s in range(4*r+1) if (8*r-2*s)**2<=8*r*(N-8))
def pairs(N):
    return [(r,s) for r in range(5,N) for s in range(minimum(N,r),r+F(r)+1)]
def designated(r,s):
    return tuple(e for e in range(1,r) if gap(r,e)+max(e-s//8,0)<=r+F(r)-s)
def budget(r,s):
    return 20*r-Q((8*r-2*s)**2,12)
def profiles(n,s,m,M):
    # all sorted n-tuples in [m,M] with sum s, by fixing the largest entry
    if n==1:
        if m<=s<=M: yield (s,)
        return
    for j in range((s+n-1)//n,min(M,s-(n-1)*m)+1):
        for pre in profiles(n-1,s-j,m,j):
            yield pre+(j,)
def orbit(p):
    return factorial(8)//prod(factorial(x) for x in Counter(p).values())
def ordered(r,s):
    # [x^s](x+...+x^(r-1))^8, inclusion-exclusion
    return sum((-1)**i*comb(8,i)*comb(s-1-i*(r-1),7)
               for i in range(9) if s-1-i*(r-1)>=7)

def best(p,choices,L,umax=None):
    # For each used loss and raw sum retain one optimal witness.
    # In the coarse pass do not yet enforce the raw bound.
    st={(0,0):(0,())}
    for rank in p:
        nxt={}
        for (loss,total),(val,w) in st.items():
            for e in (0,)+choices:
                j=loss+max(0,e-rank); u=total+e
                if j>L or (umax is not None and u>umax):continue
                key=(j,u); item=(val+min(rank,e),w+(e,))
                nxt[key]=max(nxt.get(key,(-1,())),item)
        st=nxt
    return max(st.values())

def profile_data():
    raw=[]; stages=[]; survivors=[]; before=[]; count_ordered=0
    for r,s in pairs(20):
        L=r+F(r)-s; choices=E(r,s-r)
        counts=[0]*7; O=0
        for p in profiles(8,s,1,r-1):
            w=orbit(p);O+=w
            pair=p[0]+p[1]>=r-9 and p[-1]+p[-2]<=r
            des=p[0]>=min(choices)-L
            gram=12*sum(max(0,r-2*b)**2 for b in p)+(8*r-2*s)**2<=240*r
            flags=[True,pair,pair and des,pair and des and gram]
            entry=[r,s,*p,w,int(pair),int(des),int(gram)]
            if flags[-1]:
                v,f=best(p,choices,L)
                w1,g=best(p,choices,L,F(r))
                w2,h=max(best(p,E(r,B),B-(s-r),B) for B in range(s-r,F(r)+1))
                test(v>=w1>=w2,"stage order")
                flags.extend([v>=s-r,w1>=s-r,w2>=s-r])
                tail=[v,packed(f),w1,packed(g),w2,packed(h),s-r]
                before.append([r,s,packed(p)]+tail)
                if flags[4]:survivors.append([r,s,packed(p)]+tail)
            else:flags.extend([False]*3)
            raw.append(entry+[int(x) for x in flags[4:]])
            counts=[x+y for x,y in zip(counts,flags)]
        test(O==ordered(r,s),"ordered-count discrepancy")
        count_ordered+=O
        stages.append([r,s,O,*counts])
    tot=[sum(a[i] for a in stages) for i in range(2,10)]
    test(tot[1:]==[90210,1727,787,109,13,7,6],"totals")
    print("Ordered, sorted, pair, designated, Gram, capped, raw, conditioned:",*tot)
    for r,s,p,*_ in survivors: print(f"coarse ({r},{s})  {p}")
    return raw,stages,before,survivors


def proof_data():
    cases=[]; proofs=[]
    for r,s in pairs(20):
        U=s-r
        ell=F(r)-U
        T=8*r-2*s
        W=budget(r,s)
        allowed=designated(r,s)
        if not allowed: method='designated'
        elif r==5:
            test((1+8+1)//2==r and r-1<U,"first jets")
            method='jets'
        elif r in (6,11):
            a={6:3,11:4}[r]
            test(all(max(0,b)**2>=2*a*b-a*a+1 for b in range(2-r,r,2)),"parity")
            test(2*a*T-8*(a*a-1)>W,"parity margin")
            method='parity'
        else:
            method='slice'
            for e in allowed:
                d=min(s//8,e)
                B=U+e-d
                z=r-e; Z=B-e-F(e)
                test(0<=Z<=F(z),"zero slice")
                if z in (8,15,16):
                    f={8:4,15:7,16:8}[z]
                    test(E(z,Z)==(f,),("residual frequencies",z,Z))
                    k=F(z)//f
                    q=U-d
                    reason='support'
                elif z in (17,18):
                    test(Z==F(z) and B==U,"extremal residual")
                    test(E(z,Z)=={17:(1,8,9),18:(2,8,9,10)}[z],"large residual")
                    test(F(z)>3*max(E(z,Z)) and F(z)-(z-16)-F(z-16)==F(16),"four large")
                    test(E(16,F(16))==(8,) and F(16)==4*8,"four residual eights")
                    k=4;q=32
                    reason='four large in residual'
                else:
                    test((r,s,e,z,B)==(17,48,8,9,33),"isolated case")
                    test(e-d==ell and E(17,33)==(1,8,9),"saturated")
                    test(3*9+5<33,"four large in full")
                    k=3;q=24
                    reason='three other eights'
                x=k*r-2*q
                test(0<=8*x<k*T,"Jensen domain")
                H=Q(x*x,k)+Q((T-x)**2,8-k)
                test(H>W,("gap",r,s,e))
                proofs.append([r,s,e,B,z,Z,k,q,x,H,W,H-W,reason])
        cases.append([r,s,T,W,F(r),ell,packed(E(r,U)),packed(allowed),method])
    test(Counter(x[-1] for x in cases)=={'jets':1,'parity':2,'designated':12,'slice':11},"proof classes")
    test(len(proofs)==18,"slice cases")
    print("PASS 26 pairs. 12 designated exclusions, 1 first-derivative exclusion, 2 parity exclusions, 11 pairs via 18 slices.")
    for row in proofs:print("slice",*row)
    return cases,proofs

def generate():
    test([F(j) for j in range(33,41)]==[81,83,85,88,90,93,96,100],"digit endpoints")
    test(all(2*F(u)<=5*u for u in range(41)),"moment range")
    test(all(F(i+j)>=F(i)+F(j)+min(i,j) for j in range(41) for i in range(41-j)),"merging")
    test([len(pairs(n)) for n in (18,19,20)]==[6,16,26],"pairs")
    coarse=[];slice_data=[]
    for r in range(5,20):
        coarse.append([r]+[minimum(n,r) if r<n else '-' for n in (18,19,20)]+[r+F(r)])
    for r in range(2,20):
        for e in range(1,r):
            slice_data.append([r,e,F(r-e),D(r-e,e),gap(r,e)])
    raw,stages,before,survivors=profile_data()
    cases,proofs=proof_data()
    fields="R S profile cap cap_witness raw raw_witness conditioned conditioned_witness required"
    return {
       "digits.csv":encode("u F slack",[[i,F(i),5*i-2*F(i)] for i in range(41)]),
       "ranks.csv":encode("R min18 min19 min20 max",coarse),
       "frequency.csv":encode("R e F_zero D g",slice_data),
       "pairs.csv":encode("R S T W F loss E minimum_axis_e exclusion",cases),
       "proof.csv":encode("R S e B_lower z Z k q x H W excess source",proofs),
       "profiles.csv":encode("R S r1 r2 r3 r4 r5 r6 r7 r8 orbit pair designated Gram capped raw conditioned",raw),
       "counts.csv":encode("R S ordered sorted pair designated Gram capped raw conditioned",stages),
       "gram_survivors.csv":encode(fields,before),
       "thirteen.csv":encode(fields,survivors)}
if __name__=="__main__":
    dest=root/"data"
    for name,b in generate().items():
        if sys.argv[1:]==["--emit"]:(dest/name).write_bytes(b)
        test((dest/name).read_bytes()==b,"byte mismatch: "+name)
    print("PASS 9 CSV files.")
