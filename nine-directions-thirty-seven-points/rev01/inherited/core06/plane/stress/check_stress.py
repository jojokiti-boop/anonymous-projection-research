"""Planar n=34. Read-only dependencies: check_plane.py and plane.json, one folder up.
Python 3.10+ standard library. --generate writes the certificate. No network."""
from pathlib import Path
from math import isqrt,comb
from functools import lru_cache
from itertools import combinations as choose
import json,sys
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home.parent))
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
def base_loss(q,t,cap):
    # Every four-face forces all subsets. Relabel the first to 0,1,2,3.
    # A mask has one bit per subset. Union, intersection and bit count
    # give the exact forced frequency at each label.
    vertices=range(q)
    powers=[sum(1<<sum(1<<i for i in sub) for j in range(5) for sub in choose(a,j))
            for a in choose(vertices,4)]
    links=[sum(1<<j for j in range(2**q) if (j>>i)&1) for i in vertices]
    def deficit(tuples):
        union=powers[0]
        for h in tuples:union|=h
        return sum(max(0,(union&mask).bit_count()-cap) for mask in links)
    return min(deficit(h) for h in choose(powers[1:],t-1))

@lru_cache(None)
def frequencies(q,e,f,t):
    ans=set()
    for es in choose(choose(range(q),2),e):
        edges=set(es)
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

def campaign(prior,n):
    m=9
    need(all(2*F(u)<7*u for u in range(1,2*n-1)),'moment cutoff')
    need(prior[9,4]>n,'rank four')
    need(all((10-t)*prior[t,2]>n for t in range(6,9)),'pencil cap')
    need(prior[4,2]>=5 and prior[5,2]>=6,'small subsystems')
    cert=[]; trials=[]; pressure=set()
    for r in (2,3):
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
                if T*T==m*R*(n-m):
                    need((r,R,S,n) in [(2,9,18,34),(3,9,18,34)],'tight trace')
                    need(m*(m*m-25)%n!=0,'integrality')
                    trials.append((r,R,S,'tight'))
                    continue
                A=[a for a in rankopts(R,S,n) if r==2 or a[-1]+a[-2]+a[3]<=R]
                prof=list(profiles(R,p,S-R))
                trials.append((r,R,S,len(A),prof))
                for a in A:
                    y=a[:7] if r==2 else a[:3]+a[4:7]
                    for q,e,f,t,k,b in prof:
                        need(k==0,'degree five')
                        if t:
                            pressure.add((q,t,y[-1],base_loss(q,t,y[-1])))
                            if base_loss(q,t,y[-1])>b:continue
                        need(q==p,'extra bit')
                        for x in frequencies(q,e,f,t):
                            if ok_cap(x,y,b):cert.append((r,R,S,a,(q,e,f,t,b),x))
    return {'survivors':cert,'stages':trials,'four_face_minimum_losses':sorted(pressure)}
def run():
    base=json.loads((home.parent/'plane.json').read_text())
    prior={(int(m),int(r)):row[3] for m,rec in base.items()
           for r,row in rec['by_rank'].items()}
    report=campaign(prior,34)
    rows=report['survivors']
    need(all(r==3 and q==6 and b==t==0 for r,R,S,a,(q,e,f,t,b),x in rows),'shape')
    for R in sorted({z[1]for z in rows}):
        L=[(S,e,f,''.join(map(str,a)))for r,v,S,a,(q,e,f,t,b),x in rows if v==R]
        print(R,*sorted(set(L)))
    print('Minimum four-face excesses',report['four_face_minimum_losses'])
    print('Trace obstruction',9*(81-25),'mod',34,'=',9*(81-25)%34)
    bad=prior.copy();bad[6,2]=8
    try:campaign(bad,34)
    except ValueError as ex:need(str(ex)=='pencil cap','control reason')
    else:raise ValueError('accepted weak pencil cap')
    need(not ok_cap((1,1,4,4),(1,1,3,3),1),'excess control')
    need(ok_cap((1,1,4,4),(1,1,3,3),2),'sharp cap control')
    print('Controls passed')
    return report
if __name__=='__main__':
    ans=json.dumps(run(),separators=(',',':'),sort_keys=True)+'\n'
    file=home/'stress.json'
    if '--generate' in sys.argv:file.write_text(ans)
    need(file.read_text()==ans,'certificate mismatch')
    print('PASS')
