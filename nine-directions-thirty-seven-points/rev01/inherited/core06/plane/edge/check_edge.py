"""Exact checks for the n=33 addendum. Python 3.10+, standard library only."""
from functools import lru_cache
from itertools import permutations
from math import isqrt
from pathlib import Path
import json,sys
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent))
from check_plane import F,coarse,cost,bitcap,need,survive

mod=10007
def matrices(sz):
    # First matching is the unobserved complement. First column sorted.
    perms=[[p for p in permutations(range(sz)) if p[0]==i and
                    all(j!=v for j,v in enumerate(p))] for i in range(sz)]
    def extend(rows):
        j=len(rows)
        if j==sz:
            yield rows[1:]
            return
        for p in perms[j]:
            if all(len(set(x))==j+1 for x in zip(*rows,p)):
                yield from extend(rows+[p])
    yield from extend([tuple(range(sz))])

def specialized(square,slopes):
    # Translate the first positive site to zero. Work mod a small prime.
    n=22
    rows=[]
    for z,p in zip(slopes,square):
        for i,h in enumerate(p):
            row=[0]*n
            if i:row[2*i-2:2*i]=[1,z]
            row[2*h+10:2*h+12]=[-1,-z]
            rows.append(row)
    piv=[]
    for t in range(n):
        i=len(piv)
        k=next((j for j in range(i,len(rows)) if rows[j][t]%mod),None)
        if k is None:continue
        rows[k],rows[i]=rows[i],rows[k]
        pivot=pow(rows[i][t],-1,mod)
        for j in range(i+1,len(rows)):
            if rows[j][t]%mod==0:continue
            c=rows[j][t]*pivot%mod
            for h in range(t,n):rows[j][h]=(rows[j][h]-rows[i][h]*c)%mod
        piv.append(t)
    if len(piv)==n:return n
    if len(piv)!=n-1:return None
    v=[1]*n
    for t,row in reversed(list(zip(piv,rows))):
        v[t]=-pow(row[t],-1,mod)*sum(row[h]*v[h]for h in range(t+1,n))%mod
    for z in slopes:
        values={0}|{(v[i]+z*v[i+1])%mod for i in range(0,10,2)}
        if len(values)!=6:return None
    return n-1

def check_layers():
    need(all(mod%i for i in range(2,isqrt(mod)+1)),'prime')
    exceptional=[]
    total=0
    for square in matrices(6):
        total+=1
        tested=specialized(square,[0,1,13,37,101])
        need(tested is not None,'layer obstruction')
        if tested==21:exceptional.append(square)
    need((total,len(exceptional))==(9408,6),'reduced count')
    need(specialized(exceptional[0],[1]*5) is None,'repeated nodes')
    print('layers',total,'full rank',total-len(exceptional),'rank 21 and all tie checks',len(exceptional))
    print('negative control rejected repeated nodes')
    return exceptional

@lru_cache(None)
def tri(e):
    if e<3:return 0
    v=1
    while v*(v-1)//2<e:v+=1
    return max(t*(t-1)//2+tri(e-t) for t in range(1,2*e//v+1))
def profiles(R,p,target):
    for q in range(p,R):
        for t in range(3):
            for e in range(R-q-t):
                f=R-q-t-e-1
                if f>tri(e) or f<[0,4,7][t]:continue
                if q+2*e+3*f+4*t>=target:
                    yield [q,e,f,t]
def cand(r,prior):
    m,n=9,33
    for R in range(max(m-r+1,(m+2)//2),n):
        hi=R+coarse(R,m-r)
        need(m*R>2*hi,'positive trace')
        lo=max(m,(m*R-isqrt(m*R*(n-m))+1)//2)
        for S in range(lo,hi+1):
            T=m*R-2*S
            if (n-m)*(n*R-cost(R,m,S))<T*T:continue
            if r==3 and S>3*R:continue
            if not survive(m,n,R,S,prior):continue
            if S-R>bitcap(m,r,n,R,S):continue
            need(R<=26,'face range')
            prof=list(profiles(R,m-r,S-R))
            if prof:yield [r,R,S,prof]

def run():
    base=json.loads((folder.parent/'plane.json').read_text())
    prior={(int(m),int(r)):row[3] for m,rec in base.items()
           for r,row in rec['by_rank'].items()}
    need(all(2*F(u)<7*u for u in range(1,65)),'second moment')
    need(prior[9,4]>33,'rank four')
    need(all((10-i)*prior[i,2]>33 for i in range(6,9)),'pencil cap')
    need(prior[5,2]>=6,'size five')
    results=[row for r in (2,3)for row in cand(r,prior)]
    for row in results:print(*row)
    need([(r,R,S) for r,R,S,p in results]==[(2,26,80),(3,8,16),(3,9,19),
          (3,14,36),(3,21,62),(3,23,69),(3,24,72)],'scalar survivors')
    for R,S,h in [(26,80,12),(14,36,6),(21,62,10)]:
        need(h*9>S and 24*(33*R-cost(R,2,2*h)-cost(R,7,S-2*h))<(9*R-2*S)**2,'two large ranks')
    def options(R,S,k=9,lo=1):
        if k==0:
            if not S:yield []
            return
        for v in range(lo,S//k+1):
            for rest in options(R,S-v,k-1,v):yield [v]+rest
    for R,S,expected in [(8,16,[[1]*3+[2]*5+[3],[1]*2+[2]*7]),
                         (9,19,[[1]+[2]*6+[3]*2,[2]*8+[3]])]:
        sets=[a for a in options(R,S) if 24*(33*R-sum(max(R-2*x,0)**2 for x in a))>=(9*R-2*S)**2]
        need(sets==expected,'small rank sets')
        print('rank sets',R,S,*sets)
    return dict(survivors=results,rank21=check_layers())
if __name__=='__main__':
    cert=run()
    raw=json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n'
    path=folder/'edge.json'
    if '--generate' in sys.argv:path.write_text(raw)
    need(path.read_text()==raw,'mismatched edge.json')
    print('PASS')
