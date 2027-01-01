"""D39 physical rank two, R >= 14; Python 3.10+ standard library only.
python3 -B dense39.py rows39.json [--write dense.csv] [--compare dense.csv]
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import csv, io, json

def need(x,s):
    if not x:
        raise ValueError(s)

def reject(fn,tag):
    try: fn()
    except ValueError: print("negative control rejected",tag)
    else: raise RuntimeError(tag)

def pivot(rows,p):
    """Sparse normalized row echelon form. Entries are reduced mod p."""
    basis={}
    for v in rows:
        v={i:x%p for i,x in v.items() if x%p}
        while v:
            i=min(v); s=v[i]
            if i not in basis:
                a=pow(s,-1,p)
                basis[i]={k:a*w%p for k,w in v.items()}
                break
            for k,w in basis[i].items():
                t=(v.get(k,0)-s*w)%p
                if t:v[k]=t
                else:v.pop(k,None)
    return basis

def tensor(z,d,p):
    n=len(z)
    idx=list(range(n))
    sets=lambda k:list(combinations(idx,k))
    col={u:i for i,u in enumerate(sets(d))}
    A=[]
    for w in sets(d-1):
        for weight in ([1]*n,z):
            A.append({col[tuple(sorted((*w,i)))]:weight[i] for i in idx if i not in w})
    E=pivot(A,p)
    if len(E)!=len(col)-1:return len(E),()
    v={i:1 for i in range(len(col)) if i not in E}
    for k in sorted(E,reverse=True):
        v[k]=-sum(w*v.get(i,0) for i,w in E[k].items())%p
    need(all(sum(w*v[i] for i,w in row.items())%p==0 for row in A),"kernel")
    def rank(k,fixed=()):
        M=[]
        for w in sets(d-len(fixed)-k):
            M.append({j:v.get(col.get(tuple(sorted(fixed+u+w))),0) for j,u in enumerate(sets(k))})
        return len(pivot(M,p))
    if d==2:return len(E),(rank(1),sum(x!=0 for x in v.values()))
    if d==4:return len(E),(rank(1),rank(2),min(rank(1,(i,)) for i in idx))
    return len(E),()

def contractions():
    exp={(4,2):(6,()),(5,2):(9,(3,10)),(6,3):(20,()),(7,3):(34,()),(9,4):(125,(7,15,5))}
    for p,z in [(1009,list(range(9))),(1013,[1,7,11,12,15,18,21,31,40])]:
        need(all(p%j for j in range(2,isqrt(p)+1)),"prime")
        got={(n,d):tensor(z[:n],d,p)for n,d in exp}
        print("tensor tests",p,got)
        need(got==exp,"tensor specialization")
        need(tensor([1]*9,4,p)[0]<125,"equal-node control")

def cost(h,d):
    u=h+d
    return (u+sum(i.bit_count()for i in range(u)),
            max((7*h+2*d+1)//2,8*((h+1)//2)-h+2*d))

def moment_costs():
    pairs=[(h,d)for h in range(1,10) for d in range(h//2+1) if cost(h,d)[0]>=cost(h,d)[1]]
    need(pairs==[(8,4)] and cost(8,4)==(32,32),"pencil")
    need(all(6*((h+1)//2)>cost(h,0)[0]for h in range(1,10)),"fixed quadric")
    # The q>=5 bound for 12 faces. A 4-face is already too large.
    need(all(q+2*e+3*f<20 for q in range(5,12)for e in range(12)
             for f in range(12) if q+e+f==11 and (not f or e>=3)
             and (f<2 or e>=5)),"12-face test")

def scalar(R,S):
    T=9*R-2*S
    c=F(T,270)
    E=R-T*c
    U=(R-30*c)*(R+9*c)/39-E
    return E>=0 and U>0 and U**2>39*E*c**2

@lru_cache(None)
def merges(x,cap,b):
    """All possible mergers; () as a raw record denotes no extra bit.
    Positive excess is unavoidable by cap sorting. Uncharged groups
    can be deleted one entry at a time. Equal frequencies are interchangeable.
    """
    if len(x)==7:
        return frozenset({()}) if sum(max(i-j,0)for i,j in zip(x,cap))<=b else frozenset()
    out=set()
    for i,u in enumerate(x):
        if i and u==x[i-1]:continue
        if u<=b:
            for s in merges(x[:i]+x[i+1:],cap,b-u):out.add(((u,0),)+s)
        for j in range(i+1,len(x)):
            v=x[j]
            if j>i+1 and v==x[j-1]:continue
            if u+v>cap[-1]+b:break
            y=tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(u+v,)))
            for s in merges(y,cap,b):out.add(((u,v),)+s)
    return frozenset(out)

def max_g(c):
    return max(g for h in range(c+1)for g in range(c+1)
               if 1+h+g<=c and g<=h*(h-1)//2 and (h!=3 or g<=2))

def partners(a,f,b):
    m=[min(f,max_g(v+b)) for v in a]
    while True:
        n=m[:]
        for i,g in enumerate(m):
            rest=sorted(m[:i]+m[i+1:])
            while g:
                if g==1:
                    k,minimum,pair=5,f-1,f+1
                elif g==2:
                    k,minimum,pair=(3 if a[i]+b==6 else 2),f-1,f+2
                else:
                    k,minimum,pair=3,f+1-g,f+4-g
                if rest[-k]>=minimum and rest[-k]+rest[1-k]>=pair: break
                g-=1
            m[i]=g
        if m==n:break
    u=sorted(m)
    if sum(u[:7])<3*f or u[0]+u[1]<f-1 or sum(u[:3])<f:
        return "P"
    need(f==5 and b==1 and a==[6]*4+[7]*3+[8]*2 and m==[2]*4+[3]*3+[4]*2,"P5")
    return "P5"

def planes(a,e,b):
    H=[v for v in a if v+b>=6]
    if len(H)<4:return "L"
    if b==1:
        need(sum(v>=6 for v in a)<2,"L+")
        return "L+"
    need(b==0 and len(H)<=5 and max(H)==6,"L6")
    if len(H)==5: need(e>=8,"L6 dimension")
    return "L6"

def choose(row):
    r,R,S,a,(q,e,f,t,g,b),x=row
    need(r==2 and R>=14 and sum(a)==S and len(a)==9 and sorted(a)==a,"raw")
    need(R==1+q+e+f+t+g and S-R+b==q+2*e+3*f+4*t+5*g and b>=0,"slack")
    need(q==len(x)>=7 and sorted(x)==x and x[0]>0,"frequencies")
    if g:need(g==1 and x[-5:]==[16]*5,"five")
    else:need(sum(x)==S-R+b,"weight")
    cap=tuple(a[:7])
    ways=merges(tuple(x),cap,b)
    if not ways:
        yield "none","M"
        return
    need(q in (7,8) and not g,"long merge")
    for s in sorted(ways):
        key="plain"
        E,Fo,B=e,f,b
        if s:
            ((u,v),)=s
            need(1<=u<=v and q==8,"aux")
            key=f"{u}+{v}"
            if t and t-b>=2:
                need(u<8,"high in four-face")
                yield key,"QM"
                continue
            if t and b==0:
                need(u<8 and e+1<15,"quartic after merge")
                yield key,"QE"
                continue
            if u==2:
                need(b==0 and t==0 and f==1 and cap[-1]<=4 and a[-2]<=4,"double")
                yield key,"B2"
                continue
            need(u==1,"low merge")
            E+=1; B+=1
        if t:
            need(B<=2,"quartic repetitions")
            if t==1 and E>=15 and Fo>=7:
                need(min(a)+B<12,"smallest cap")
                yield key,"Q12"
            else:yield key,"Q"
            continue
        need(B<=1,"cubic repetitions")
        if Fo<=1:
            if (R,S)==(14,34):
                need(Fo==1 and B==0 and (a[2]<4 or a[0]<4 and a[-3]<=4),"C14")
                yield key,"C14"
            else:
                need(0<=Fo<=1 and E<=8 and R<=17 and scalar(R,S),"moment signs")
                yield key,"T"
        elif Fo==2:
            yield key,planes(a,E,B)
        else:
            yield key,partners(a,Fo,B)

def audit(rows):
    h=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    need(h=="257fef6e1280c5f4e1901077cb804932d1361b642b5d3bd100b03617e860d893","input digest")
    output=io.StringIO(newline="")
    w=csv.writer(output,lineterminator="\n")
    w.writerow(["raw0","r","R","S","a","branch","rule"])
    count=Counter();n=0
    for i,row in enumerate(rows):
        r,R,S,a,prof,x=row
        if r!=2 or R<14:continue
        n+=1
        choices=list(choose(row))
        need(len(set(k for k,_ in choices))==len(choices)>0,"branch")
        for k,name in choices:
            count[name]+=1
            w.writerow([i,r,R,S," ".join(map(str,a)),k,name])
    print("raw",n,"branches",sum(count.values()),"rules",sorted(count.items()))
    need(n==2203,"dense count")
    return output.getvalue().encode("ascii")

if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("raw")
    ap.add_argument("--write")
    ap.add_argument("--compare")
    args=ap.parse_args()
    rows=json.loads(Path(args.raw).read_bytes())
    if isinstance(rows,dict):rows=rows["rows"]
    contractions()
    moment_costs()
    result=audit(rows)
    reject(lambda:audit(rows[1:]),"deletion")
    reject(lambda:audit(rows[:338]+rows[339:340]+rows[339:]),"substitution")
    need(not scalar(14,34) and scalar(14,33),"scalar boundary")
    need(set(choose(rows[348]))=={("1+1","T"),("1+2","T"),("2+2","B2")},"multi-read")
    bad=json.loads(json.dumps(rows[1765])); bad[3]=[14]*9; bad[2]=126
    reject(lambda:list(choose(bad)),"corrupt quartic profile")
    if args.write:Path(args.write).write_bytes(result)
    if args.compare:need(result==Path(args.compare).read_bytes(),"ledger")
    print("PASS dense finite hypotheses only")
