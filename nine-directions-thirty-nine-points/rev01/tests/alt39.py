"""Second check of the rank-two R>=14 ledger. Python 3.10+.
Run python3 -B alt39.py rows39.json dense.csv.
No imports from the primary check. Uses one exact integer specialization,
integer echelon elimination, set partitions and explicit partner subsets.
The shared assumptions and the geometric implications are in Dense39.md.
"""
from math import gcd, comb
from pathlib import Path
from collections import Counter
from itertools import combinations
from hashlib import sha256
from functools import lru_cache
import csv
import json
import sys

def demand(ok, message):
    if not ok:
        raise ValueError(message)

def primitive(v):
    d=gcd(*v)
    return [c//d for c in v] if d>1 else v

def exact(A, kernel=False):
    """Integer echelon with gcd content reduction. Supply a one-dimensional kernel if requested."""
    B=A.copy()
    pivots=[]
    m=len(B)
    n=len(B[0])
    for j in reversed(range(n)):
        k=len(pivots)
        candidates=[i for i in range(k,m) if B[i][j]]
        if not candidates:continue
        r=min(candidates,key=lambda i:abs(B[i][j]))
        pivots.append(j)
        B[r],B[k]=B[k],B[r]
        v=B[k]
        for i in candidates:
            if i==r:i=k
            elif i==k:i=r
            if i==k:continue
            w=B[i]
            g=gcd(w[j],v[j])
            a,b=v[j]//g,w[j]//g
            B[i]=primitive([a*x-b*y for x,y in zip(w,v)])
    if not kernel:return len(pivots)
    demand(len(pivots)==n-1,"kernel dimension")
    x=[int(i not in pivots)for i in range(n)]
    for p,v in reversed(list(zip(pivots,B))):
        t=-sum(c*u for c,u in zip(v,x))
        x=[a*v[p]for a in x];x[p]=t
        x=primitive(x)
    demand(any(x) and all(sum(a*b for a,b in zip(row,x))==0 for row in A),"substitution")
    return x

def arithmetic_tests():
    nodes=(2,5,6,9,13,22,34,41,56)
    for n,d,null in [(4,2,0),(5,2,1),(6,3,0),(7,3,1),(9,4,1)]:
        subsets=lambda j:[k for k in range(1<<n) if k.bit_count()==j]
        cols=subsets(d)
        equations=[]
        for u in subsets(d-1):
            active=[int(u&v==u) for v in cols]
            equations.append(active)
            equations.append([nodes[(v^u).bit_length()-1] if allowed else 0
                              for v,allowed in zip(cols,active)])
        rank=exact(equations)
        demand(rank+null==len(cols),"contraction rank")
        print("integer specialization",nodes[:n],"degree",d,"rank",rank)
        if d!=4 and n!=5:continue
        sol=dict(zip(cols,exact(equations,True)))
        def flatten(k,s=0):
            return exact([[sol.get(a|b|s,0)for b in subsets(d-k-s.bit_count())]
                          for a in subsets(k)])
        if n==5:demand(flatten(1)==3 and all(sol.values()),"quadratic support")
        else:
            ranks=[flatten(1),flatten(2)]+[flatten(1,1<<i) for i in range(n)]
            print("quartic flattenings and fixed-label ranks",ranks)
            demand(ranks[0]>=7 and ranks[1]>=15 and min(ranks[2:])>=5,"quartic ranks")
    # Minimum intersection bill by summing a rank choice at each node.
    # A total rank drop of at most mh-2d is allowed for a degree-m pencil.
    def load(n):
        return n+sum(n//(2*j)*j+max(0,n%(2*j)-j) for j in (1,2,4,8,16))
    for degree,count,top,want in [(0,6,9,[]),(1,8,9,[(8,4,32)]),(2,9,2,[])]:
        accepts=[]
        for h in range(1,top+1):
            best={0:0}
            for _ in range(count):
                nxt={}
                for drop,price in best.items():
                    for v in range(h+1):
                        t=drop+h-v
                        nxt[t]=min(nxt.get(t,10**4),price+(v+1)//2)
                best=nxt
            for d in range(degree*h//2+1):
                cost=min(bill for drop,bill in best.items() if drop+2*d<=degree*h)
                if cost<=load(h+d): accepts.append((h,d,cost))
        demand(accepts==want,"polynomial pencil")
    # At 12 faces and >=5 bits a fourth face is impossible. Two triangles
    # would already need five edges. Enumerate q,e,triangle counts directly.
    for q in range(5,12):
        for f in range(12-q):
            edges=11-q-f
            if edges>=(0 if f==0 else 3 if f==1 else 5):
                demand(11+edges+2*f<20,"12-face bound")
    # The case with <=4 bits and cap four pays at most 16.

@lru_cache(None)
def partitions(frequencies,slack):
    """Generate unordered nonempty boxes from greatest to least bit.
    The auxiliary bin only needs its total weight."""
    states={(0,())}
    for left,x in reversed(list(enumerate(frequencies))):
        new=set()
        for lost,boxes in states:
            if len(boxes)<7:
                new.add((lost,tuple(sorted(boxes+((x,),)))))
            if len(boxes)+left<7:continue
            if lost+x<=slack:new.add((lost+x,boxes))
            for old in set(boxes):
                others=list(boxes);others.remove(old)
                others.append((x,)+old)
                new.add((lost,tuple(sorted(others))))
        states=new
    return [(lost,boxes,sorted(map(sum,boxes)))for lost,boxes in states if len(boxes)==7]

def options(x,b,capacities):
    out={}
    for lost,boxes,totals in partitions(tuple(x),b):
        # Minimum unavailable credit. Sorting maximizes the capped sum.
        credit=sum(min(v,w)for v,w in zip(totals,capacities))
        if credit<sum(x)-b:continue
        big=[group for group in boxes if len(group)>1]
        demand(not lost and len(big)<=1 and all(len(y)==2 for y in big),"long or auxiliary")
        if big:
            u,v=big[0]
            out[str(u)+"+"+str(v)]=u
        else:out["plain"]=0
    return out or {"none":-1}

@lru_cache(None)
def compatible(c,f):
    """Unordered partners are tried explicitly with simultaneous updates."""
    domains=[{g for g in range(f+1) if any(
        g<=comb(h,2) and (h!=3 or g<3) for h in range(cost-g))}
        for cost in c]
    positions=set(range(9))
    def possible(i,g):
        if not g:return True
        intersection=min(g,2)
        need=5 if g==1 else 2 if g==2 and c[i]!=6 else 3
        others=[j for j in positions-{i} if g+max(domains[j])-intersection>=f-1]
        for block in combinations(others,need):
            if all(g+max(domains[u])+max(domains[v])-2*intersection>=f
                   for u,v in combinations(block,2)):
                return True
        return False
    while True:
        reduced=[{v for v in values if possible(i,v)} for i,values in enumerate(domains)]
        if reduced==domains:break
        domains=reduced
    hi=list(map(max,domains))
    for size,target in [(7,3*f),(3,f),(2,f-1)]:
        if any(sum(sub)<target for sub in combinations(hi,size)):return "P"
    # Pair sums force g_i=2 on each of these first four labels. Every
    # possible containing partner of dimension >=4 is one of the same two.
    demand(f==5 and c==(7,)*4+(8,)*3+(9,)*2 and hi==[2]*4+[3]*3+[4]*2,"P5")
    return "P5"

def signs(R,S):
    D=270
    v=9*R-2*S
    E=D*R-v*v
    U=(D*R-30*v)*(D*R+9*v)-39*D*E
    return E>=0 and U>0 and U*U>39**3*D*E*v*v

def rule(R,S,a,F,u):
    if u<0:return "M"
    q,e,f,t,g,b=F
    demand(not g and q==7+int(u>0),"assignment")
    if t and u:
        demand(u<8,"large digit")
        if t>=2+b:return "QM"
        if b==0:
            demand(e<=13,"merged quadratic dimension")
            return "QE"
    if u>1:
        demand(u==2 and t==b==0 and f==1 and sum(v>4 for v in a)<=1,"mixed cubic")
        return "B2"
    e+=u
    b+=u
    costs=tuple(v+b for v in a)
    demand(R==8+e+f+t and S+b==R+7+2*e+3*f+4*t,"ordinary profile")
    if t:
        demand(b<=2,"quartic budget")
        if e<15 or f<7 or t>1:return "Q"
        demand(any(v<12 for v in costs),"quartic fixed slice")
        return "Q12"
    demand(b<2,"cubic budget")
    if f>=3:return compatible(costs,f)
    if f==2:
        nh=sum(v>=6 for v in costs)
        if nh<=3:return "L"
        if b:
            demand(sum(v>5 for v in a)<=1,"simultaneous price")
            return "L+"
        demand(nh in (4,5) and max(a)==6 and (nh<5 or e>7),"two-dimensional rows")
        return "L6"
    if signs(R,S):
        demand(e<=8 and R-8<=9,"moment case")
        return "T"
    demand((R,S,f,b)==(14,34,1,0),"failed signs")
    eligible=sum(v>3 for v in a)
    demand(eligible<7 or eligible<9 and sum(v>=5 for v in a)<=2,"bipartite support")
    return "C14"

def collect(data):
    rows=data.get("rows") if isinstance(data,dict) else data
    demand(len(rows)==5105 and rows==sorted(rows),"row array")
    demand(sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
           =="257fef6e1280c5f4e1901077cb804932d1361b642b5d3bd100b03617e860d893","fixed arithmetic")
    record={}
    for i,(r,R,S,a,F,x) in enumerate(rows):
        if r!=2 or R<=13:continue
        q,e,f,t,g,b=F
        weight=sum(k*j for k,j in enumerate(F[:-1],1))
        demand(R==1+sum(F[:-1]) and sum(a)==S==R+weight-b and len(a)==9,"profile")
        demand(q==len(x)>=7 and a==sorted(a) and x==sorted(x),"order")
        demand((g==0 and sum(x)==weight) or (g==1 and x==[1]*(q-5)+[16]*5),"faces")
        for name,u in options(x,b,a).items():
            record[i,name]=(2,R,S,tuple(a),rule(R,S,a,F,u))
    return record

def verify(record,lines):
    seen={}
    for i,r,R,S,word,name,decision in lines:
        k=(int(i),name)
        demand(k not in seen,"duplicate key")
        seen[k]=(int(r),int(R),int(S),tuple(map(int,word.split())),decision)
    demand(seen==record,"branch mismatch")

if __name__=="__main__":
    raw,ledger=map(Path,sys.argv[1:])
    arithmetic_tests()
    record=collect(json.loads(raw.read_bytes()))
    with ledger.open(encoding="utf-8",newline="") as f:
        header,*lines=csv.reader(f)
    demand(header=="raw0 r R S a branch rule".split(),"header")
    verify(record,lines)
    changes=[lines[1:],lines[1:]+[lines[1]],[lines[0][:-1]+["M" if lines[0][-1]!="M" else "T"]]+lines[1:]]
    for bad in changes:
        try:verify(record,bad)
        except ValueError:pass
        else:raise RuntimeError("altered ledger escaped")
    print("partner cases, pencil arithmetic, signs and partitions passed")
    print("raw",len(set(i for i,k in record)),"branches",len(record))
    print(sorted(Counter(row[-1] for row in record.values()).items()))
    print("PASS independent dense ledger, three corruptions rejected")
