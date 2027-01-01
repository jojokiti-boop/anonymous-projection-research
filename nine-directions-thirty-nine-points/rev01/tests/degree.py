"""Independent mass-39 reconstruction (adapted from D38 Rev01, Kotaro Tanzawa) using degree-ordered graphs. Python 3.10+."""
from collections import Counter, defaultdict
import hashlib, json, sys
from itertools import combinations
from math import comb
from functools import cache
from pathlib import Path

N = 39

def req(ok,why):
    if not ok:
        raise ValueError(why)

def pop(u):
    # Counts bit b by completed runs and the last partial run.
    return sum((u//(2*b))*b+max(0,u%(2*b)-b) for b in (1,2,4,8,16,32,64))

F = list(map(pop,range(2*N)))
req(all(2*F[u]<7*u for u in range(1,2*N-1)),'quadratic cutoff')

# Least square cost for positive block ranks summing to A.
@cache
def least(R,k,A):
    if A<k:
        return 10**9
    if k==1:
        return max(0,R-2*A)**2
    return min(max(0,R-2*a)**2+least(R,k-1,A-a) for a in range(1,A-k+2))

def budget(R,S,p,W):
    # j active slopes with total weight h, plus two omitted leaders.
    budgets=[0]
    for j in range(1,p+1):
        m=0
        for h in range(j,S):
            rem=S-h
            if rem<9-j or j*((rem-(7-j))//2)<h:
                continue
            if least(R,j,h)+least(R,9-j,rem)<=W:
                m=h
        budgets.append(m)
    V={1:0}
    for k in range(1,R):
        U={}
        for old,credit in V.items():
            for i in range(1,min(old,R-old)+1):
                size=old+i
                if k*i>F[size]:
                    continue
                c=min(credit+F[i]+i,budgets[min(k,p)],F[size])
                U[size]=max(U.get(size,0),c)
        if k>=p and U.get(R,-1)>=S-R:
            return True
        V=U
    return False

def small(R,S):
    if S>=18:
        return True
    table={2:[2],3:[3,4],4:[5,6,8],5:[6,9,12,16],6:[9,12,18,24,32],
           7:[14,18,24,36,48,64],8:[21,24,36,48,72,96,128]}
    for h in range(1,R+1):
        for t in range(1,10):
            if h>t or S<18-t or t>=2*h or t>h+F[h]:
                continue
            if t==9 and (h!=R or S!=9):
                continue
            cost=((2+t-h)*2**(h-1)+1)//2
            if t in table:
                cost=max(cost,table[t][h-2])
            q=N//cost
            if q<R-h+1:
                continue
            g=min(9-t,h+F[h]-t)
            if 9-t==g or (9-t-g)*(R-h+1-q//2) <= S-t-2*g:
                return True
    return False

def ranks(r,R,S,W):
    # First choose largest entries. Bound remaining square cost by exact DP.
    def tail(rem,k,top,credit,already):
        if k==0:
            if rem==0:
                a=already[::-1]
                if a[0]+a[1]>=R-18 and a[-1]+a[-2]+(a[3] if r==3 else 0)<=R:
                    yield a
            return
        if least(R,k,rem)>credit:
            return
        for a in range((rem+k-1)//k,min(top,rem+1-k)+1):
            diff=credit-max(0,R-2*a)**2
            if diff>=0:
                yield from tail(rem-a,k-1,a,diff,already+(a,))
    yield from tail(S,9,R-1,W,())

def upper_array():
    # Link deletion bound for signatures only. Saturate level-wise.
    M=[[0]*N for _ in range(5)]
    for e in range(N):
        M[1][e]=comb(e,2)
    for j in range(2,5):
        for i in range(1,N):
            v=next(v for v in range(j,N+1) if comb(v,j)>=i)
            for h in range(1,i+1):
                if h*v<=i*j:
                    M[j][i]=max(M[j][i],M[j][i-h]+M[j-1][h])
    return M

MAX=upper_array()

def signatures(p,R,S):
    # Largest faces first, e forced by R.
    for g in range((R-1-p)//5+1):
        for t in range(0,R-p-g):
            if g>MAX[4][t]:
                continue
            for f in range(R-p-g-t):
                if t>MAX[3][f]:
                    continue
                lim=R-1-g-t-f
                # Wbit = 2(R-1)-q+f+2t+3g.
                for q in range(p,min(lim,3*R-2+f+2*t+3*g-S)+1):
                    e=lim-q
                    if f<=MAX[2][e] and e<=MAX[1][q]:
                        yield q,e,f,t,g

def pre():
    counts=Counter()
    opts=defaultdict(list)
    for R in range(7,N):
        for S in range(9,R+F[R]+1):
            T=9*R-2*S
            req(T>0,'trace')
            if T*T>270*R:
                continue
            W=(30*N*R-T*T)//30
            if least(R,9,S)>W or not small(R,S):
                continue
            for r,p in ((3,6),(2,7)):
                if R<=p or (r==3 and S>3*R) or not budget(R,S,p,W):
                    continue
                A=list(ranks(r,R,S,W))
                counts['rRS']+=1
                counts['words']+=len(A)
                for sig in signatures(p,R,S):
                    q,e,f,t,g=sig
                    sl=3*R-2+f+2*t+3*g-q-S
                    h=max(i+1 for i,x in enumerate(sig) if x)
                    for a in A:
                        cap=a[:7] if r==2 else a[:3]+a[4:7]
                        # Largest h caps after appending copies of max.
                        if sum(max(0,2**(h-1)-cap[min(i,p-1)]) for i in range(q-h,q))>sl:
                            continue
                        opts[sig].append((r,R,S,a,cap+(cap[-1],)*(q-p),sl))
    print('pre-filter',sorted(counts.items()),'candidate signatures',len(opts),'candidate word/signature pairs',sum(map(len,opts.values())),flush=True)
    print('graph ranges by vertices',sorted((q,min(e for v,e,*_ in opts if v==q),max(e for v,e,*_ in opts if v==q)) for q in set(s[0] for s in opts)),flush=True)
    return opts
@cache
def degree_lists(k,twice,limit):
    if not k:
        return ((),) if twice==0 else ()
    return tuple((a,)+b for a in range(min(limit,twice),(twice+k-1)//k-1,-1)
                 for b in degree_lists(k-1,twice-a,a))

@cache
def possible(ds):
    if not ds or ds[0]==0:
        return True
    if ds[0]>=len(ds) or ds[ds[0]]==0:
        return False
    return possible(tuple(sorted((x-(i<ds[0]) for i,x in enumerate(ds[1:])),reverse=True)))

@cache
def extensions(tail,colors,n):
    ids=[i for i,x in enumerate(tail) if x]
    return tuple(J for J in combinations(ids,n)
                 if all(i==0 or colors[i]!=colors[i-1] or i-1 in J for i in J))

def graphs(ds):
    n=len(ds)
    adj=[0]*n
    def rec(i,tail):
        if not any(tail):
            yield adj
            return
        if not possible(tuple(sorted(tail,reverse=True))):
            return
        keys=tuple((ds[j],adj[j]) for j in range(i+1,n))
        for J in extensions(tail[1:],keys,tail[0]):
            nxt=list(tail[1:])
            for x in J:
                j=i+1+x
                nxt[x]-=1
                adj[j]|=1<<i
                adj[i]|=1<<j
            yield from rec(i+1,tuple(nxt))
            for x in J:
                j=i+1+x
                adj[j]^=1<<i
                adj[i]^=1<<j
    yield from rec(0,ds)

def family(q,e,tasks):
    fs=defaultdict(set)
    for f,t in tasks:
        fs[f].add(t)
    mf,mt=min(fs),min(t for f,t in tasks)
    ans=defaultdict(set)
    G=D=0
    for ds in degree_lists(q,2*e,q-1):
        if sum(comb(x,2) for x in ds)<3*mf or sum(comb(x,3) for x in ds)<4*mt:
            continue
        # An edge (i,j) can be in at most min(d_i,d_j)-1 triangles.
        if sum(sorted((min(x,y)-1 for x,y in combinations(ds,2)),reverse=True)[:e])<3*mf:
            continue
        base=tuple(i+1 for i in ds)
        for adj in graphs(ds):
            G+=1
            tri=[(i,j,h) for i in range(q) for j in range(i+1,q) if adj[i]>>j&1
                 for h in range(j+1,q) if adj[i]&adj[j]&(1<<h)]
            if len(tri)<mf:
                continue
            D+=1
            fours=[]
            if any(max(ts)>0 for ts in fs.values()):
                ix={s:1<<i for i,s in enumerate(tri)}
                for i,j,h in tri:
                    for k in range(h+1,q):
                        if adj[i]&adj[j]&adj[h]&(1<<k):
                            quad=(i,j,h,k)
                            fours.append((quad,sum(ix[t] for t in combinations(quad,3))))
            for f,ts in fs.items():
                if len(fours)<min(ts):
                    continue
                for subset in combinations(range(len(tri)),f):
                    v=list(base)
                    mask=0
                    for x in subset:
                        mask|=1<<x
                        for j in tri[x]:
                            v[j]+=1
                    if 0 in ts:
                        ans[(f,0)].add(tuple(sorted(v)))
                    if not max(ts):
                        continue
                    extra=[Q for Q,bits in fours if mask&bits==bits]
                    for t in ts-{0}:
                        for quads in combinations(extra,t):
                            w=v.copy()
                            for quad in quads:
                                for j in quad:
                                    w[j]+=1
                            ans[(f,t)].add(tuple(sorted(w)))
    return ans,G,D

def code(v):
    return sum(((1<<a)-1)<<(64*i) for i,a in enumerate(v))

def rebuild(opts):
    tasks=defaultdict(set)
    rows=[]
    for (q,e,f,t,g),items in opts.items():
        if g:
            x=(1,)*(q-5)+(16,)*5
            for r,R,S,a,cap,sl in items:
                req(sum(max(i-j,0) for i,j in zip(x,cap))<=sl,'five check')
                rows.append((r,R,S,a,(q,e,f,t,1,sl),x))
        else:
            tasks[q,e].add((f,t))
    for q,e in sorted(tasks):
        A,G,D=family(q,e,tasks[q,e])
        start=len(rows)
        for (f,t),xs in A.items():
            indexed=[(code(x),x) for x in xs]
            for r,R,S,a,cap,sl in opts[q,e,f,t,0]:
                encoded=code(cap)
                for value,x in indexed:
                    if (value&encoded).bit_count()>=S-R:
                        rows.append((r,R,S,a,(q,e,f,t,0,sl),x))
        print('q',q,'e',e,'graphs',G,'triangle filter',D,'frequencies',sum(map(len,A.values())),'rows',len(rows)-start,flush=True)
    return sorted(rows)

def main():
    rows=rebuild(pre())
    print('R counts',sorted(Counter(r[1] for r in rows).items()))
    print('raw',len(rows),'profiles',len(set(x[:5] for x in rows)),'tags',len(set(x[:4] for x in rows)))
    raw=json.dumps(rows,separators=(',',':')).encode()
    print('compact JSON (rows only, no LF) sha256',hashlib.sha256(raw).hexdigest())
    if '--write' in sys.argv:
        Path(sys.argv[sys.argv.index('--write')+1]).write_bytes(raw)
    if len(sys.argv)>1 and sys.argv[1]!='--write':
        data=json.loads(Path(sys.argv[1]).read_bytes())
        if isinstance(data,dict):
            data=data['rows']
        want=json.loads(raw)
        req(data==want,'independent row mismatch')
        print('PASS exact ordered row equality')
        for label,bad in [('deletion',data[1:]),('replacement',data[:-1]+data[:1])]:
            req(bad!=want,'corruption escaped')
            print('control rejected',label)
    req(len(rows)==len(set(rows))==5105,'row count / duplicates')
if __name__=='__main__':
    main()
