"""Integer generation from the printed bounds. Python 3.10+, no raw tables required."""
from functools import cache
from itertools import combinations as subsets
from math import comb
from collections import Counter
from pathlib import Path
import json
HERE=Path(__file__).resolve().parents[1]/'certificates'
# P11 lower bounds used only as stated ordinary lemmas, indexed by p, then s-2.
P={2:(2,),3:(3,4),4:(5,6,8),5:(6,9,12,16),6:(9,12,18,24,32),
   7:(14,18,24,36,48,64),8:(21,24,36,48,72,96,128)}
def require(ok,msg):
    if not ok:raise RuntimeError(msg)
@cache
def weight(n):
    return sum(i.bit_count() for i in range(n))
def square(R,n,a):
    # min sum of n squared nonnegative trace lower bounds when the ranks total a
    q,m=divmod(a,n)
    return (n-m)*max(R-2*q,0)**2+m*max(R-2*q-2,0)**2
@cache
def sized(u,p):
    # at least p bits
    if p>=u:return -999
    if p==1:return weight(u)
    return min(weight(u),max(sized(u-i,p-1)+weight(i)+i
                                  for i in range(1,min(u//2,weight(u)//p)+1)))
@cache
def charges(n,r,R,S):
    # greedy deletion of r directions. A bit slice uses at most j remaining slopes.
    T=9*R-2*S
    @cache
    def budget(j):
        return max([0]+[a for a in range(j,S-9+j+1)
                   if a+2*((a+j-1)//j)+7-j<=S and
                   (n*R-square(R,j,a)-square(R,9-j,S-a))*(n-9)>=T*T])
    @cache
    def exact(u,k):
        if u>2**k or u<=k:return -999
        if k==0:return 0
        return min(weight(u),budget(min(k,9-r)),
                 max(i+weight(i)+exact(u-i,k-1)
                     for i in range(1,min(u//2,weight(u)//k,u-k)+1)))
    return max(exact(R,k) for k in range(9-r,R))
def rankone(n,R,S):
    if S>=18:return True
    for p in range(18-S,10):
        if p==9 and S!=9:continue
        for u in range(p//2+1,min(p,R)+1):
            if p==9 and u!=R:continue
            layer=(2**(u-1)*(p-u+2)+1)//2
            if 2<=p<=8:layer=max(layer,P[p][u-2])
            g=min(9-p,u+weight(u)-p)
            if g<0:continue
            q=R-u+1
            if g<9-p:q=max(q,2*(q-(S-p-2*g)//(9-p-g)))
            if q*layer<=n:return True
    return False
def ranklist(n,r,R,S):
    W=n*R-(9*R-2*S)**2//(n-9)-int((9*R-2*S)**2%(n-9)>0)
    def extend(prefix,tail,remaining):
        k=9-len(prefix)
        if k==0:
            if tail==0 and remaining>=0:
                if prefix[-2]+prefix[-1]+(prefix[3] if r==3 else 0)>R:return
                if sum(prefix[:2])<R+1-n//2:return
                yield prefix
            return
        lo=prefix[-1] if prefix else 1
        if tail<lo*k or square(R,k,tail)>remaining:return
        for x in range(lo,tail//k+1):
            yield from extend((*prefix,x),tail-x,remaining-max(0,R-2*x)**2)
    yield from extend((),S,W)
@cache
def upper(m,j):
    # j-faces to (j+1)-faces via deletion of a positive minimum-degree vertex
    if m==0:return 0
    if j==1:return comb(m,2)
    Nv=j
    while comb(Nv,j)<m:Nv+=1
    return max(upper(m-h,j)+upper(h,j-1) for h in range(1,j*m//Nv+1))
@cache
def sizes(R,r,T):
    def extend(w,free):
        if not free:
            b=sum((1+i)*h for i,h in enumerate(w))-T
            if b>=0:yield tuple(w+[0]*(5-len(w))+[b])
            return
        if len(w)==5:return
        for m in range(1,min(free,upper(w[-1],len(w)))+1):
            yield from extend(w+[m],free-m)
    return [s for q in range(9-r,R) for s in extend([q],R-q-1)]
@cache
def faces(q,e,f,t):
    # face sets as bitmasks, up to relabelling one triangle or up to two tetrahedra
    def level(j):
        return [sum(1<<i for i in u) for u in subsets(range(q),j)]
    pairs,triples,quads=map(level,(2,3,4))
    def inside(a,b):return a&b==a
    def boundary(j,L,faces):
        return {x for x in L if any(inside(x,g) for g in faces)}
    def cliques(L,required,j):
        return [g for g in L if sum(inside(x,g) for x in required)==j]
    if t>=2:
        seeds=[{15,(1<<i)-1+16*((1<<(4-i))-1)} for i in range(max(0,8-q),4)]
    else:seeds=[{15}] if t else [set()]
    found=set()
    for K in seeds:
        C=boundary(3,triples,K) if K else ({7} if f else set())
        E=boundary(2,pairs,C)
        if len(C)>f or len(E)>e:continue
        for links in subsets(sorted(set(pairs)-E),e-len(E)):
            graph=E.union(links)
            opts=sorted(set(cliques(triples,graph,3))-C) if len(C)<f else []
            for fs in subsets(opts,f-len(C)):
                tris=C.union(fs)
                opts4=sorted(set(cliques(quads,tris,4))-K) if len(K)<t else []
                for gs in subsets(opts4,t-len(K)):
                    allfaces=graph.union(tris,K,gs)
                    counts=tuple(sorted(1+sum(g>>i&1 for g in allfaces) for i in range(q)))
                    found.add(counts)
    return sorted(found)
def fits(x,y,b):
    require(len(x)==len(y),'cap length')
    return sum(max(0,i-j) for i,j in zip(x,y))<=b
def raw(n):
    require(all(2*weight(u)<7*u for u in range(1,2*n-1)),'moment cutoff')
    # rank >=4, pencils >=6 use P11 and six-row ordinary cutoff
    require(n<min(45,4*10,3*P[7][0],2*P[8][0]),'lift range')
    rows=[]; stages=[]
    for r in (2,3):
        p=9-r
        for R in range(p+1,n):
            hi=R+sized(R,p)
            require(9*R>2*hi,'positive trace')
            for S in range(9,min(hi,3*R if r==3 else hi)+1):
                T=9*R-2*S
                if T*T>9*(n-9)*R:continue
                if T*T>(n-9)*(n*R-square(R,9,S)):continue
                if not rankone(n,R,S):continue
                if S-R>charges(n,r,R,S):continue
                A=list(ranklist(n,r,R,S))
                H=sizes(R,r,S-R)
                stages.append((r,R,S,len(A),H))
                for a in A:
                    y=a[:7] if r==2 else a[:3]+a[4:7]
                    for profile in H:
                        q,e,f,t,g,b=profile
                        cap=y+(y[-1],)*(q-p)
                        j=5 if g else 4 if t else 3 if f else 2 if e else 1
                        if not fits((1,)*(q-j)+(2**(j-1),)*j,cap,b):continue
                        geom=faces(q,e,f,t) if not g else [(1,)*(q-5)+(16,)*5]
                        for x in geom:
                            if fits(x,cap,b):rows.append((r,R,S,a,profile,x))
    return {'rows':sorted(rows),'stages':stages}
def save(data,path,write=False):
    string=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
    if write:path.write_text(string)
    require(path.read_text()==string,path.name+' certificate mismatch')
def generate(write):
    for n in (36,37):
        data=raw(n); rows=data['rows']
        print('positive mass bound',n,'raw',len(rows),'profiles',len(set(x[:-1] for x in rows)),
              'rank strings with tags',len(set(x[:4] for x in rows)))
        print('arithmetic counts',sorted(Counter(x[:3] for x in rows).items()))
        save(data,HERE/f'rows{n}.json',write)
        yield n,rows
if __name__=='__main__':
    import sys
    for n,rows in generate('--write' in sys.argv):pass
