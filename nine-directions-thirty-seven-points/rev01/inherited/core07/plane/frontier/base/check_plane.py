"""Check the eight row counts used in the planar proof. Requires Python >=3.10, standard library only."""
from functools import lru_cache as cache
from math import isqrt
from pathlib import Path
import json, sys

def need(ok,msg):
    if not ok: raise ValueError(msg)

@cache(None)
def F(u):
    return sum(i.bit_count() for i in range(u))

@cache(None)
def coarse(u,p):
    # at least p bits, no Gram caps yet
    if u<=p:return -10**6
    if p<=1:return F(u)
    return min(F(u),max(e+F(e)+coarse(u-e,p-1)
                        for e in range(1,min(F(u)//p,u//2)+1)))

def cost(R,p,s):
    # min of the sum of squared positive parts in p buckets of total s
    if not p:return 0 if s==0 else 10**12
    q,z=divmod(s,p)
    return (p-z)*max(R-2*q,0)**2+z*max(R-2*q-2,0)**2

def bitcap(m,r,n,R,S):
    # called only in the small finite range below
    T=m*R-2*S
    @cache(None)
    def cap(p):
        p=min(p,m-r)
        if not p:return 0
        for a in range(S-(m-p),p-1,-1):
            if a+2*((a+p-1)//p)+m-p-2>S:continue
            w=cost(R,p,a)+cost(R,m-p,S-a)
            if (n-m)*(n*R-w)>=T*T:return a
        return 0
    @cache(None)
    def sub(u,p):
        # exactly p bits after binary encoding and slicing
        if u<p+1 or u>2**p:return -10**6
        if p==0:return 0
        bound=min(F(u),cap(p))
        return min(bound,max(e+F(e)+sub(u-e,p-1)
                               for e in range(1,min(F(u)//p,u//2,u-p)+1)))
    return max(sub(R,p) for p in range(m-r,R))

def survive(m,n,R,S,prior):
    if S>=2*m:return True
    for p in range(2*m-S,m+1):
        if p==m and S!=m:continue
        for s in range((p+2)//2,min(p,R)+1):
            if p==m and s!=R:continue
            # one layer by chamber count, incl case p=1
            block=(2**(s-1)*(p-s+2)+1)//2
            if 2<=p<m:block=max(block,prior[p,s])
            g=min(m-p,s+F(s)-p)
            if g<0:continue
            q=R-s+1
            if g<m-p:
                a=(S-p-2*g)//(m-p-g)
                q=max(q,2*(q-a))
            if q*block<=n:return True
    return False

def stressed(m,r,n,R,S,prior):
    if (m,r,n,R,S)!=(9,3,32,8,16):
        return True
    # Any nonbalanced allocation of S to m positive integer ranks
    # raises the minimum squared sum by at least 8 here.
    if (n-m)*(n*R-cost(R,m,S)-8)>=(m*R-2*S)**2:return True
    need(all((m-t+1)*prior[t,2]>n for t in range(6,m)),'pencil cap')
    need(2*(R-5)*prior[5,2]>n,'external rank-one direction')
    return False

# Explicit P6 witnesses. Verify coefficient by coefficient on a basis below.
# Vector entries are d, a, b', g and then w_0 through w_m.
DUAL={
    6: [3, 8, 6, 4, 0, 1, 0, 0, 0, 0, 0],
    7: [7, 8, 4, 20, 0, 0, 2, 0, 0, 0, 0, 0],
    8: [12, 62, 46, 26, 0, 5, 3, 0, 0, 0, 0, 0, 0],
    9: [6, 23, 15, 25, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0],
}

# Last tested exclusion for physical ranks 2, 3, 4 and 5, respectively.
# The entries specify tests. The lower bounds follow only after gram succeeds.
CUTOFF={
    6: (8,8,8,8),
    7: (13,12,15,16),
    8: (20,19,20,24),
    9: (32,32,29,27),
}
LIMIT={6:8,7:16,8:32,9:33}

def gram(m,r,n,prior):
    # The moment cutoff is tested for all sizes up to n.
    if not (m in LIMIT and 2<=r<=5 and m<=n<=LIMIT[m]):
        raise ValueError("Gram range")
    need(all(2*F(u)<(m-2)*u for u in range(1,2*n-1)),'moment cutoff')
    counts=[0]*3
    for R in range(max(m-r+1,(m+2)//2),n):
        hi=R+coarse(R,m-r)
        T=m*R-2*hi
        need(T>0,'positive trace')
        lo=max(m,(m*R-isqrt(m*R*(n-m))+1)//2)
        for S in range(lo,hi+1):
            counts[0]+=1
            T=m*R-2*S
            if (n-m)*(n*R-cost(R,m,S))<T*T:continue
            # Largest pencil has size <=6 in this range by layer bounds.
            if r==3 and m==9 and n<=32 and S>3*R:continue
            if not survive(m,n,R,S,prior):continue
            if not stressed(m,r,n,R,S,prior):continue
            counts[1]+=1
            if S-R>bitcap(m,r,n,R,S):continue
            counts[2]+=1
            return False,counts,[R,S]
    return True,counts,None

def check_id(m,c):
    need(m in DUAL,"row count")
    need(len(c)==m+5 and c[0]>0 and all(type(x)==int and x>=0 for x in c),'format')
    d,a,b,g,*w=c
    for j in range(m//2+1):
        z=[int(t==j or t==m-j)for t in range(m+1)]
        h,u=[0],[0]
        for i,v in enumerate(z):
            h.append(h[-1]+v)
            u.append(u[-1]+i*v)
        u+=2*[u[-1]]
        test=a*z[0]+b*z[1]+g*h[3]+sum(v*(u[t+3]+u[t+1]-m*h[t+1]) for t,v in enumerate(w))
        need(d*h[-1]==test,'identity')

def layers(m,r,prior,t):
    need(3<=r<=m<=9,"layer range")
    h=m-r
    chamber=(2**(r-3)*(8+4*h+h*(h+2-t))+1)//2
    proj=min((m-u+1)*prior[u,r-1] for u in range(t+r-3,m))
    pencil=(m-t+1)*prior[t,2]
    return max(chamber,proj,pencil)

def run():
    prior={}
    tables={}
    for m in range(2,10):
        dual=DUAL.get(m,[])
        if m>=6:
            check_id(m,dual)
            d,a,b,g=dual[:4]
        table={}
        for r in range(m,1,-1):
            D=(a+b+g*(m-r+2)+2*d-1)//(2*d) if m>=6 else m
            L=m
            if r>=3:
                L=min(layers(m,r,prior,t)for t in range(2,m-r+3))
            info=None
            G=m
            if m in CUTOFF and r<=5:
                n=CUTOFF[m][r-2]
                ok,totals,_=gram(m,r,n,prior)
                need(ok,'claimed exclusion')
                G=n+1
                info=[n,totals]
                if n<LIMIT[m]:
                    ok,_,_=gram(m,r,n+1,prior)
                    need(not ok,'next relaxed model')
            v=max(m,D,L,G,m+int(4<=m<=5))
            if r<m:v=min(v,prior[m,r+1])
            prior[m,r]=v
            table[str(r)]=[D,L,G,v,info]
        tables[str(m)]={'dual':dual,'by_rank':table}
        print(m,prior[m,2]-1)
    need((9-7+1)*prior[7,2]>32 and (9-8+1)*prior[8,2]>32,'pencil bound')
    need([prior[m,2] for m in range(2,10)]==[2,3,5,6,9,14,21,33],'planar bound')
    need(min(prior[9,r] for r in range(4,10))==45,'rank four and higher')
    for m in range(6,10):
        c=tables[str(m)]['dual'].copy()
        c[2]+=1
        try:check_id(m,c)
        except ValueError as e:need(str(e)=='identity','rejection reason')
        else:raise ValueError('corruption accepted')
    print('Four signed identities and four tamper controls passed')
    return tables

if __name__=='__main__':
    report=run()
    path=Path(__file__).with_name('plane.json')
    raw=json.dumps(report,sort_keys=True,separators=(',',':'))+'\n'
    if '--generate' in sys.argv:path.write_text(raw)
    need(path.read_text()==raw,'certificate difference')
    print('PASS')
