"""D39, fresh outer enumeration. Uses only the C++ frequency oracle shared with secondary.
Independent of both Python generators. Compare compact full arrays for 38 and 39.
"""
from pathlib import Path
from collections import Counter
from itertools import product
from math import comb
from functools import cache
import hashlib,json,sys,zipfile,tempfile,subprocess
root=Path(__file__).resolve().parents[1]
def ok(x,msg):
    if not x: raise ValueError(msg)
P=[(),(),(2,),(3,4),(5,6,8),(6,9,12,16),(9,12,18,24,32),
   (14,18,24,36,48,64),(21,24,36,48,72,96,128)]
@cache
def wt(u):
    if u<2:return 0
    return wt(u//2)+wt((u+1)//2)+u//2
def affordable(n,R,S):
    if S>=18:return True
    for t in range(18-S,10):
        for h in range(t//2+1,min(t,R)+1):
            if t==9 and (h!=R or S!=9):continue
            cost=((1<<(h-1))*(2+t-h)+1)//2
            if P[t]:cost=max(cost,P[t][h-2])
            for g in range(min(9,h+wt(h))-t+1):
                u=9-t-g
                if n//cost>=R-h+1 and (not u or (R-h+1-n//cost//2)*u<=S-t-2*g):return True
    return False
def minimum(R,m,s):
    x,y=divmod(s,m)
    return (m-y)*max(0,R-2*x)**2+y*max(0,R-2*x-2)**2
def possible(R,S,p,W):
    budgets=[0]
    for j in range(1,p+1):
        budget=0
        for h in range(S-9+j,j-1,-1):
            if j*((S-h-7+j)//2)<h:continue
            if minimum(R,j,h)+minimum(R,9-j,S-h)<=W:
                budget=h;break
        budgets.append(budget)
    # Work backwards in required credit. Only demanded credit is propagated.
    @cache
    def reach(m,k,c):
        if k==0:return m==1 and c<=0
        if m<=k or m>2**k or c>min(wt(m),budgets[min(p,k)]):return False
        return any(reach(m-i,k-1,max(0,c-i-wt(i))) for i in range(min(m//2,wt(m)//k),0,-1))
    return any(reach(R,k,S-R) for k in range(p,R))
def partitions(R,m,s,W,lo=1):
    if not m:
        if not s and W>=0:yield ()
        return
    if s<m*lo or minimum(R,m,s)>W:return
    for a in range(lo,s//m+1):
        c=max(0,R-2*a)**2
        for j in range(1,m+1):
            if s-j*a<(m-j)*(a+1):continue
            for rest in partitions(R,m-j,s-j*a,W-j*c,a+1):
                yield (a,)*j+rest
@cache
def bound(j,m):
    if m==0:return 0
    if j==1:return comb(m,2)
    d=next(v for v in range(j,40) if comb(v,j)>=m)
    return max(bound(j-1,i)+bound(j,m-i) for i in range(1,m*j//d+1))
@cache
def profiles(R,p):
    res=[]
    for q in range(p,R):
        for e in range(min(bound(1,q),R-q-1)+1):
            for f in range(min(bound(2,e),R-q-e-1)+1):
                for g in (0,1):
                    t=R-1-q-e-f-g
                    if t<0 or t>bound(3,f) or g>bound(4,t):continue
                    res.append((q,e,f,t,g))
    return res
def search(n):
    ok(all(2*wt(u)<7*u for u in range(1,2*n-1)),'quadratic')
    queries={};large=[];words=0
    for R in range(7,n):
        for S in range(9,R+wt(R)+1):
            T=9*R-2*S
            ok(T>0,'trace')
            W=n*R-(T*T+n-10)//(n-9)
            if T*T>9*(n-9)*R or minimum(R,9,S)>W or not affordable(n,R,S):continue
            for r,p in [(2,7),(3,6)]:
                if R<=p or (r==3 and S>3*R) or not possible(R,S,p,W):continue
                sig=[]
                for q,e,f,t,g in profiles(R,p):
                    b=q+2*e+3*f+4*t+5*g+R-S
                    if b<0:continue
                    h=5 if g else 4 if t else 3 if f else 2 if e else 1
                    sig.append(((q,e,f,t,g,b),h))
                for a in partitions(R,9,S,W):
                    if a[0]+a[1]+n//2<=R or sum(a[-2:])+int(r==3)*a[3]>R:continue
                    words+=1
                    active=a[:7] if r==2 else a[:3]+a[4:7]
                    for spec,h in sig:
                        q,e,f,t,g,b=spec
                        c=active+(a[6],)*(q-p)
                        if sum(max(0,2**(h-1)-v) for v in c[-h:])>b:continue
                        row=(r,R,S,a,spec)
                        if g:large.append((*row,(1,)*(q-5)+(16,)*5))
                        else:queries.setdefault(spec[:4],[]).append((row,c))
    print('independent arithmetic',n,words,len(queries),len(large),flush=True)
    return queries,large
def oracle(qs):
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'faces'
        subprocess.run(['g++','-std=c++17','-O3',str(root/'tests/face_cache.cpp'),'-o',str(exe)],check=True)
        inp=''.join(('%d %d %d %d\n'%sig) for sig in sorted(qs))
        ret=iter(subprocess.check_output([exe],input=inp.encode()).splitlines())
    answer={}
    for sig in sorted(qs):
        *tag,G,m=map(int,next(ret).split());ok(tuple(tag)==sig,'header')
        answer[sig]=[tuple(map(int,next(ret).split())) for j in range(m)]
    ok(next(ret,None)==None,'end')
    return answer
def run():
    with zipfile.ZipFile(root/'reference/D38_Rev01_Release.zip') as z:
        old=z.read('D38_Rev01_Release/data/rows38.json')
    one,two=search(38),search(39)
    freq=oracle(set(one[0])|set(two[0]))
    for (ds,rows),target in [(one,old),(two,(root/'data/rows39.json').read_bytes())]:
        for sig,pairs in ds.items():
            # Frequency lists sorted ascending. Stop as soon as the loss is too high.
            for row,c in pairs:
                b=row[4][-1]
                for x in freq[sig]:
                    loss=0
                    for i in range(len(c)-1,-1,-1):
                        if x[i]>c[i]:
                            loss+=x[i]-c[i]
                            if loss>b: break
                    else:rows.append(row+(x,))
        raw=json.dumps(sorted(rows),separators=(',',':')).encode()
        ok(raw==target,'full census')
        print('third enumeration exact',len(rows),hashlib.sha256(raw).hexdigest())
if __name__=='__main__':run()
