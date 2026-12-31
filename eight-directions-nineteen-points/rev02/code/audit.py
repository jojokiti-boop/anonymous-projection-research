#!/usr/bin/env python3
"""8D19. Exact finite certificates, Python >=3.10. No imports from Rev01."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from io import StringIO
from math import factorial,prod
import argparse, csv

BASE = Path(__file__).resolve().parent.parent
def require(b,reason):
    if not b: raise AssertionError(reason)

# Count by complete and partial digit blocks, not by popcount.
@lru_cache(None)
def F(u):
    require(0 <= u <= 38, "F domain")
    return sum((u//(2*h))*h+max(0,u%(2*h)-h) for h in [1,2,4,8,16,32])

def trace_ok(n,r,s):
    t=8*r-2*s
    return t<=0 or t*t<=8*(n-8)*r

def floor_sum(n,r):
    return next(s for s in range(4*r+1) if trace_ok(n,r,s))

# Enumerate integer partitions of a positive slice total, ignoring part order.
# An empty partition is the single partition of zero. No assumption of squarefreeness.
def partitions(t,b):
    if not t: yield (); return
    for p in range(min(t,b),0,-1):
        for tail in partitions(t-p,p):
            yield (p,)+tail

@lru_cache(None)
def slice_record(r,e):
    opts=[(sum(F(j) for j in p),p) for p in partitions(e,r-e)]
    best,w=max(opts)
    return (len(opts),best,w,e+F(r-e)+best)

def freq(r,s):
    return tuple(e for e in range(1,r) if slice_record(r,e)[3]>=s-r)

def positive_sq(b): return max(0,b)**2
def profiles(total,k,small,big):
    if k==0:
        if total==0: yield ()
        return
    for a in range(max(small,total-(k-1)*big),min(big,total//k)+1):
        for tail in profiles(total-a,k-1,a,big):
            yield (a,)+tail

def fmt(xs): return ' '.join(map(str,xs))
def csv_text(header,rows):
    stream=StringIO()
    out=csv.writer(stream,lineterminator='\n')
    out.writerow(header.split())
    out.writerows(rows)
    return stream.getvalue()

REF18=[10,14,17,20,23,26,30,33,36,40,43,47,50]
REF19=[10,13,16,19,22,26,29,32,36,39,42,46,49,53]
REFHI=[10,13,16,20,22,25,28,32,35,39,43,48,50,53]
REFE={5:(1,2,3),6:(2,3,4),7:(3,),8:(4,),9:(1,4,5),
      12:(4,6,8),14:(6,7),15:(7,),16:(8,),17:(1,8,9),18:(2,8,9,10)}
REF18KEPT={5:(10,10,(1,2,3),0),8:(20,20,(4,),0),15:(43,43,(7,),0),
           16:(47,48,(8,),1),17:(50,50,(1,8,9),0)}

def validate_rank_table(claim,n):
    require(claim==[(r,floor_sum(n,r),r+F(r)) for r in range(5,n)],"rank rows differ")
def validate_frequency(claim,r,s):
    require(tuple(claim)==freq(r,s),"frequency list differs")

def digit_check():
    cube=[0,0]
    for u in range(2,39):
        cube.append(max(cube[j]+cube[u-j]+min(j,u-j) for j in range(1,u)))
    require(cube==list(map(F,range(39))),"cube recurrence")
    require(all(2*F(u)<=5*u for u in range(1,39)),"second moment")
    require(cube[33:]==[81,83,85,88,90,93],"endpoints")
    for x in range(39):
        for y in range(39-x):
            require(F(x+y)>=F(x)+F(y)+min(x,y),"binary inequality")
    return [[u,F(u),cube[u],5*u-2*F(u)] for u in range(39)]

def old():
    validate_rank_table([(r,REF18[r-5],REFHI[r-5]) for r in range(5,18)],18)
    kept={r:(a,r+F(r),freq(r,a),r+F(r)-a)
          for r in range(5,18) if (a:=floor_sum(18,r))<=r+F(r)}
    require(kept==REF18KEPT,"Rev01 finite table")
    require(3*9+5<33 and min(32+a+3*max(a,9-a) for a in range(1,18))>50,"old quotient")
    print("PASS Rev01: all 13 rows, 5 retained; rank-17 quotient endpoint checked.")

def weighted(r,s):
    t=8*r-2*s
    require(t>0,"positive T in retained rows")
    budget=19*r-Q(t*t,11)
    if r==9:
        require(r%2==1 and all(positive_sq(b)>=8*b-15 for b in range(2-r,r,2)),"odd")
        return (0,0,8*t-120,budget)
    k,a={(17,49):(3,7),(17,50):(4,8),(18,53):(3,8)}[r,s]
    E=freq(r,s)
    h=min(e for e in E if e>=8)
    small=max(e for e in E if e<8)
    require((k-1)*max(E)+(9-k)*small<s-r,"heavy count")
    require(h-(r+F(r)-s)>=a,"cap loss")
    c=r-2*a
    require(0<=8*c<t,"Jensen branch")
    return (k,a,k*c*c+Q((t-k*c)**2,8-k),budget)

def secondary(r,s):
    low={(9,22):3,(17,49):6,(17,50):7,(18,53):7}[(r,s)]
    loss=r+F(r)-s
    small=tuple(e for e in freq(r,s) if e<=low+loss)
    if r in (9,17):
        require(small==(1,) and F(r-2)+2<s-r,"two isolated units")
    else:
        require(small==(2,) and s-r-2-F(2)==F(16) and freq(16,48)==(8,),"zero slice 16")
    if r==9: bound=5*(low+1)+3
    else:
        bonus=0
        if (r,s)==(17,49):
            require(2*9+6*1<s-r and loss==1,"at least two ranks 8")
            bonus=2
        bound=5*(low+1)+bonus+(3*(r-8)+1)//2
    require(bound>s,"secondary sum")
    return low,bound


def row(r,s):
    E=freq(r,s)
    validate_frequency(REFE[r],r,s)
    L=r+F(r)-s
    base=max(1,min(E)-L)
    if 8*base>s:
        reason="one designated derivative"
    elif r==5:
        require((1+8+1)//2==r and r-1<s-r,"first derivative dimension")
        reason="first derivatives"
    elif r==12:
        require(L==0 and 8*base==s and base==4 and (s-r)==5*4,"five axes")
        require(s-r-4-F(4)==F(8) and freq(8,20)==(4,) and 4*4>F(8),"zero slice 8")
        reason="zero slice"
    else:
        k,a,need,budget=weighted(r,s)
        require(need>budget,"weighted trace")
        low,bound=secondary(r,s)
        return [r,s,L,fmt(E),base,"weighted trace + joint derivatives",k,a,need,budget,need-budget,low,bound]
    return [r,s,L,fmt(E),base,reason]+['']*7

def profile_audit(r,s):
    # Symmetric necessary conditions only. Ordered assignments counted by orbit size.
    # No symmetry among physical points or matchings is imposed.
    E=freq(r,s); loss=r+F(r)-s
    cutoff=max(1,min(E)-loss)
    t=8*r-2*s
    totals=[0]*7
    examples={}
    for p in profiles(s,8,1,r-1):
        totals[0]+=1
        totals[1]+=factorial(8)//prod(factorial(m) for m in Counter(p).values())
        if p[-1]+p[-2]>r or p[0]+p[1]<r-8: continue
        totals[2]+=1
        if p[0]<cutoff: continue
        totals[3]+=1
        examples.setdefault('coarse',p)
        if r in (17,18):
            a0=max(e for e in E if e<8)
            k=next(j for j in range(9) if j*max(E)+(8-j)*a0>=s-r)
            if sum(max(0,8-b) for b in p[-k:])>loss: continue
        totals[4]+=1
        if 11*sum(positive_sq(r-2*b) for b in p)+t*t>11*19*r: continue
        totals[5]+=1
        examples.setdefault('weighted',p)
        if r==5 or r==12: continue  # separate row arguments checked in row()
        totals[6]+=1
    require(totals[6]==0,"unresolved profile")
    # Independent count via eight ordered positive bounded ranks.
    a=[1]+[0]*s
    for _ in range(8):
        a=[sum(a[max(0,j-r+1):j]) for j in range(s+1)]
    require(a[s]==totals[1],"orbit sizes")
    return [r,s]+totals+[fmt(examples.get(stage,())) for stage in ['coarse','weighted']]

def compute():
    ds=digit_check()
    old()
    validate_rank_table([(r,REF19[r-5],REFHI[r-5]) for r in range(5,19)],19)
    table=[]
    for n in range(8,20):
        for r in range(5,n):
            lo=floor_sum(n,r)
            require(trace_ok(n,r,lo) and not trace_ok(n,r,lo-1),"lower endpoint")
            table.append([n,r,lo,r+F(r),int(lo<=r+F(r))])
    records=[]
    for r in range(2,19):
        for e in range(1,r):
            count,d,w,cap=slice_record(r,e)
            records.append([r,e,count,d,fmt(w),cap])
    pairs=[(r,s) for r in range(5,19) for s in range(floor_sum(19,r),r+F(r)+1)]
    require(len(pairs)==16 and len(set(r for r,s in pairs))==11,"count")
    outcomes=[row(*p) for p in pairs]
    print("PASS 19: 14 ranks, 11 scalar survivors, 16 (R,S) rows.")
    for r in outcomes:
        print("R=%2d S=%2d loss=%d E={%s}  %s"%(r[0],r[1],r[2],r[3],r[5]),end='')
        if r[6]!='': print(f"  gap={r[10]}  secondary S>={r[12]}",end='')
        print()
    profiles_csv=[profile_audit(*p) for p in pairs]
    print("Rank vectors by stage:", [sum(x[i] for x in profiles_csv) for i in range(2,9)])
    print("PASS all finite rows closed. These tests do not certify the ordinary lemmas.")
    return {
      "digits.csv":csv_text("u F cube_max slack_twice",ds),
      "ranks.csv":csv_text("n R S_min S_max survives",table),
      "slices.csv":csv_text("R e partitions D maximizing_partition B_upper",records),
      "outcomes.csv":csv_text("R S loss E min_rank exclusion high_count high_rank needed budget gap low_cutoff secondary_S_lower",outcomes),
      "profiles.csv":csv_text("R S sorted ordered pair_cap designated heavy weighted final coarse_example weighted_example",profiles_csv)
    }

def verify_files(actual,expected):
    require(set(actual)==set(expected),"file set")
    for k,v in expected.items():
        require(actual[k]==v,"changed certificate "+k)

if __name__=="__main__":
    pa=argparse.ArgumentParser()
    pa.add_argument('--emit',action='store_true',help="maintainer mode to regenerate CSVs")
    args=pa.parse_args()
    data=compute()
    dest=BASE/'data'
    if args.emit:
        for k,v in data.items(): (dest/k).write_bytes(v.encode())
    verify_files({k:(dest/k).read_bytes().decode() for k in data},data)
    print("PASS five CSV certificates agree byte-for-byte.")
