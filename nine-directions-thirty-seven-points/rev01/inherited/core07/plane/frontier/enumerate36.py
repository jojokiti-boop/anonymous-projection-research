"""Planar b=36 reduction. Read-only dependencies: check_plane.py and plane.json, in the adjacent base directory.
Python 3.10+ standard library. --generate writes the certificate. No network."""
from pathlib import Path
from math import isqrt,comb
from functools import lru_cache
from itertools import combinations as choose
import json,sys
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home/'base'))
from check_plane import F,coarse,cost,bitcap,need,survive
@lru_cache(None)
def shadow(e,k):
    if not e:return 0
    if k==1:return comb(e,2)
    v=k
    while comb(v,k)<e:v+=1
    return max(shadow(e-d,k)+shadow(d,k-1) for d in range(1,k*e//v+1))

def profiles(R,p,target):
    for q in range(p,R):
        for e in range(min(R-q,shadow(q,1)+1)):
            for f in range(min(R-q-e,shadow(e,2)+1)):
                for t in range(min(R-q-e-f,shadow(f,3)+1)):
                    k=R-1-q-e-f-t
                    if k>shadow(t,4):continue
                    b=q+2*e+3*f+4*t+5*k-target
                    if b>=0:yield q,e,f,t,k,b

@lru_cache(None)
def frequencies(q,e,f,t):
    ans=set()
    forced=set(choose(range(3),2)) if f else set()
    for es in choose(sorted(set(choose(range(q),2))-forced),e-len(forced)):
        edges=set(es)|forced
        es=tuple(edges)
        tris=[a for a in choose(range(q),3) if all(j in edges for j in choose(a,2))]
        for ts in choose(tris,f):
            sets=set(ts)
            quads=[a for a in choose(range(q),4) if all(j in sets for j in choose(a,3))] if t else []
            for fs in choose(quads,t):
                fr=tuple(sorted(1+sum(i in h for h in es+ts+fs)for i in range(q)))
                ans.add(fr)
    return sorted(ans)

def rankopts(R,S,n):
    def gen(k,s,h,w):
        if not k:
            if s==0 and w>=0:yield []
            return
        if cost(R,k,s)>w:return
        for i in range(h,s//k+1):
            for tail in gen(k-1,s-i,i,w-max(R-2*i,0)**2):yield [i]+tail
    T=9*R-2*S
    for a in gen(9,S,1,n*R-(T*T+n-10)//(n-9)):
        if a[-1]+a[-2]<=R and a[0]+a[1]>=R+1-n//2:yield a

def ok_cap(x,y,b):
    return sum(max(a-c,0) for a,c in zip(x,y))<=b

from itertools import chain
@lru_cache(None)
def blocks(q,e,f,t,k):
    ans=set()
    if not t:return frequencies(q,e,f,t)
    if k:
        need(k==1,'size-five pattern')
        return [(1,)*(q-5)+(16,)*5]
    U=list(choose(range(q),4))
    starts=[(U[0],)] if t==1 else [(U[0],tuple(range(h))+tuple(range(4,8-h))) for h in range(max(0,8-q),4)]
    for initial in starts:
        E={a for u in initial for a in choose(u,2)}
        F={a for u in initial for a in choose(u,3)}
        if len(E)>e or len(F)>f:continue
        for es in choose(sorted(set(choose(range(q),2))-E),e-len(E)):
            graph=E|set(es)
            poss=[a for a in choose(range(q),3) if a not in F and set(choose(a,2))<=graph]
            for ts in choose(poss,f-len(F)):
                faces=F|set(ts)
                extra=[a for a in U if a not in initial and set(choose(a,3))<=faces]
                for more in choose(extra,t-len(initial)):
                    alls=tuple(chain(graph,faces,initial,more))
                    fr=tuple(sorted(1+sum(i in a for a in alls)for i in range(q)))
                    ans.add(fr)
    return sorted(ans)

def campaign(prior,n):
    m=9
    need(all(2*F(u)<7*u for u in range(1,2*n-1)),'moment cutoff')
    need(prior[9,4]>n,'rank four')
    need(all((10-t)*prior[t,2]>n for t in range(7,9)),'pencil cap')
    need(prior[4,2]>=5 and prior[5,2]>=6,'small subsystems')
    cert=[]; trials=[]
    for limit in (2,5):
        r=2 if limit==2 else 3
        p=m-r
        for R in range(p+1,n):
            lo=max(m,(m*R-isqrt(m*R*(n-m))+1)//2)
            hi=R+coarse(R,p)
            need(m*R>2*hi,'positive trace')
            for S in range(lo,hi+1):
                T=m*R-2*S
                if (n-m)*(n*R-cost(R,m,S))<T*T:continue
                if r==3 and S>3*R:continue
                if not survive(m,n,R,S,prior):continue
                if S-R>bitcap(m,r,n,R,S):continue
                A=[a for a in rankopts(R,S,n) if r==2 or a[-1]+a[-2]+a[8-limit]<=R]
                prof=list(profiles(R,p,S-R))
                trials.append((limit,R,S,len(A),prof))
                for a in A:
                    y=a[:7] if r==2 else a[:8-limit]+a[9-limit:7]
                    for q,e,f,t,k,b in prof:
                        if k and not ok_cap((1,)*(q-5)+(16,)*5,y+[y[-1]]*(q-p),b):continue
                        if t and not ok_cap((1,)*(q-4)+(8,)*4,y+[y[-1]]*(q-p),b):continue
                        if f and not ok_cap((1,)*(q-3)+(4,)*3,y+[y[-1]]*(q-p),b):continue
                        for x in blocks(q,e,f,t,k):
                            if ok_cap(x,y+[y[-1]]*(q-p),b):cert.append((limit,R,S,a,(q,e,f,t,k,b),x))
    return {'survivors':cert,'stages':trials}
def run():
    base=json.loads((home/'base/plane.json').read_text())
    prior={(int(m),int(r)):row[3] for m,rec in base.items()
           for r,row in rec['by_rank'].items()}
    report=campaign(prior,36)
    canonical=json.dumps(report,sort_keys=True,separators=(',',':'))+'\n'
    file=home/'raw.json'
    if '--generate' in sys.argv:file.write_text(canonical)
    need(file.read_text()==canonical,'b36 enumeration mismatch')
    rows=report['survivors']
    found=sorted(set((r,R,S,''.join(map(str,a)),sh) for r,R,S,a,sh,x in rows))
    from collections import Counter
    print('arithmetic residue',len(rows),'rows and',len(found),'rank/profile pairs')
    for x,k in sorted(Counter((r,R,S,sh)for r,R,S,a,sh in found).items()):print(*x,k)
    print('enumeration PASS')
if __name__=='__main__': run()
