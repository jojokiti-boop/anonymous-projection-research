#!/usr/bin/env python3
"""Exact exclusion of seven triples and 44 chambers over arbitrary real directions.
See rigid44.md for the reduction. Polynomial coefficients are in ascending order.
"""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter, deque
from functools import lru_cache
from pathlib import Path
import csv, io, sys
if not __debug__:
    raise SystemExit("omit -O")

def lab(s):
    return ('w' if 0 in s else 'c')+''.join('-0+'[i+1] for i in s)

def poly(a):
    return ' '.join(map(str,a)) or '0'

def certificate(name,header,rows):
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(header.split())
    out.writerows(rows)
    b=buf.getvalue().encode('ascii')
    f=Path(__file__).resolve().parents[1]/'data'/(name+'.csv')
    if sys.argv[1:]==['--emit']:f.write_bytes(b)
    assert f.read_bytes()==b,name
    print('PASS',f.name,len(rows),'certificate rows.')

V=range(8)
TRIPLES=list(combinations(V,3))
A='012 034 056 135 146 236 245'
B='012 034 056 135 146 236 247'
C='012 034 056 135 146 237 457'
D='012 034 056 135 147 246 257'

def triples(s):
    return tuple(tuple(map(int,x)) for x in s.split())

def coverage():
    T={t:1<<i for i,t in enumerate(TRIPLES)}
    def seq(tt,n):
        if n==0:
            yield 0
            return
        for i,t in enumerate(tt):
            if len(tt)-i < n:break
            sub=[u for u in tt[i+1:] if len(set(u)&set(t))<=1]
            for v in seq(sub,n-1):
                yield T[t]+v
    todo=set(seq(TRIPLES,7))
    assert len(todo)==22080
    print('PASS seven triples without repeated pairs on eight labels:',len(todo))
    for k,(name,sz) in enumerate(zip((A,B,C,D),(240,5040,10080,6720))):
        lab=triples(name)
        orbit={sum(T[tuple(sorted((p[i],p[j],p[l])))] for i,j,l in lab) for p in permutations(V)}
        assert len(orbit)==sz and orbit<=todo
        todo-=orbit
        print('PASS orbit',chr(65+k),len(orbit))
    assert not todo

def trim(p):
    p=tuple(p)
    while p and not p[-1]:p=p[:-1]
    return p
def add(a,b):
    return trim(x+y for x,y in zip(a+(0,)*max(len(b)-len(a),0),b+(0,)*max(len(a)-len(b),0)))
def neg(a):
    return tuple(-i for i in a)
def sub(a,b):
    return add(a,neg(b))
def mul(a,b):
    if not a or not b:return ()
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]+=v*w
    return trim(c)
def sign(a):
    if not a:return 0
    if min(a)>=0:return 1
    if max(a)<=0:return -1
    return None
def absolute(a):
    assert sign(a) in (1,-1)
    return a if sign(a)==1 else neg(a)
def cross(a,b):
    return tuple(sub(mul(a[i],b[j]),mul(a[j],b[i])) for i,j in [(1,2),(2,0),(0,1)])
def dot(a,b):
    c=()
    for i,j in zip(a,b):
        c=add(c,mul(i,j))
    return c

Z=()
U=(1,)
Y=(0,1)
S=(1,1)
bins=[('(-inf,-1)',neg(S),U),('(-1,0)',neg(Y),S),('(0,1)',Y,S),('(1,inf)',S,U)]
neg_bin=('(-inf,0)',neg(Y),U)
def vectors(case,p,q):
    a,b,d,g=(U,Z,Z),(Z,U,Z),(Z,Z,U),(U,U,U)
    c=(neg(U),neg(U),Z)
    e=(U,Z,U)
    f=(Z,U,U)
    if case==B:
        h=(sub(p,q),neg(q),p)
    if case==C:
        c=(neg(p),neg(q),Z)
        h=(p,q,add(p,q))
    if case==D:
        c=(sub(q,p),neg(p),Z)
        e=(q,Z,p)
        h=(mul(q,sub(p,q)),mul(p,p),mul(p,sub(p,q)))
    return [a,b,c,d,e,f,g,h]
def equations(P,case):
    @lru_cache(None)
    def determinant(i,j,k):
        return dot(cross(P[i],P[j]),P[k])
    @lru_cache(None)
    def sg(i,j,k):
        v=sign(determinant(i,j,k))
        assert v is not None
        return v
    assert tuple(t for t in TRIPLES if sg(*t)==0)==triples(case)
    G=defaultdict(list)
    faces=set()
    for i,j in combinations(V,2):
        F=tuple(k for k in V if sg(i,j,k)==0)
        if F in faces:continue
        faces.add(F)
        r=next(k for k in V if k not in F)
        for tau in (-1,1):
            E=[]
            for h,f in product(F,(-1,1)):
                s=tuple(tau*sg(i,j,y) if y not in F else f*sg(h,r,y) for y in V)
                assert s.count(0)==1 and s[h]==0
                E.append(s)
            assert len(set(E))==len(F)*2
            for u in E:
                i0=u.index(0)
                for v in E:
                    j0=v.index(0)
                    if len(F)==2:
                        if i0==j0 and u!=v:G[u].append((v,U,U))
                    elif i0!=j0:
                        k=next(k for k in F if k not in (i0,j0))
                        if u[k]!=v[k]:
                            a=absolute(determinant(i0,r,k))
                            b=absolute(determinant(j0,r,k))
                            G[u].append((v,a,b))
    assert len(faces)==14 and len(G)==70 and sum(map(len,G.values()))==224
    return G

def scales(G,case,tag,comparisons):
    used={}
    paths={}
    cnt=Counter()
    bad=0
    for source in G:
        if source in used:continue
        k=len(cnt)
        used[source]=(k,U,U)
        paths[source]=lab(source)
        Q=deque([source])
        while Q:
            u=Q.popleft()
            cnt[k]+=1
            _,a,b=used[u]
            for v,h,g in G[u]:
                w,z=mul(a,h),mul(b,g)
                if v not in used:
                    used[v]=(k,w,z)
                    paths[v]=paths[u]+' '+lab(v)
                    Q.append(v)
                else:
                    j,d,e=used[v]
                    assert j==k
                    gap=sub(mul(w,e),mul(z,d))
                    if case==B:assert not gap
                    if sign(gap) in (-1,1):  # mixed coefficients give no certificate
                        bad+=1
                        comparisons.append(('C' if case==C else 'D',tag,
                                            paths[u]+' '+lab(v),paths[v],
                                            poly(w),poly(z),poly(d),poly(e),poly(gap),sign(gap)))
    return cnt,used,bad

def partners(P,used,rows):
    assert max(u[0] for u in used.values())==1
    common=U
    for _,a,b in used.values():
        common=mul(common,b)
    H=defaultdict(dict)
    for w,(g,a,b) in used.items():
        h=w.index(0)
        left=w[:h]+(-1,)+w[h+1:]
        right=w[:h]+(1,)+w[h+1:]
        L=a
        for u,(_,_,d) in used.items():
            if u!=w:L=mul(L,d)
        assert mul(L,b)==mul(common,a)
        v=tuple(mul(i,L) for i in P[h])
        z=(Z,Z,Z)
        step=(v,z) if g==0 else (z,v)
        H[left][right]=step
        H[right][left]=tuple(tuple(neg(x) for x in v) for v in step)
    root=(-1,1,-1,-1,-1,-1,-1,-1)
    assert root in H and len(H)==44
    roots=[lab(next(w for w,(g,_,_) in used.items() if g==j)) for j in range(2)]
    paths={root:lab(root)}
    Y0={root:((Z,Z,Z),)*2}
    Q=deque([root])
    while Q:
        u=Q.popleft()
        for v,w in H[u].items():
            a=tuple(tuple(add(x,y) for x,y in zip(s,t)) for s,t in zip(Y0[u],w))
            if v in Y0:
                assert Y0[v]==a
            else:
                Y0[v]=a
                paths[v]=paths[u]+' '+lab(v)
                Q.append(v)
    assert len(Y0)==44
    witnesses=[]
    for v,(a,b) in sorted(Y0.items()):
        if v[7]!=1 or v.count(-1)%2==root.count(-1)%2:continue
        h,k=cross(a,P[7]),cross(b,P[7])
        cert=next((i for i in range(3) if sign(h[i]) is not None and sign(k[i]) is not None
                    and sign(h[i])*sign(k[i])>=0 and (h[i] or k[i])),None)
        assert cert is not None,(v,h,k)
        witnesses.append(cert)
        rows.append((*roots,lab(v),paths[v],cert,poly(h[cert]),poly(k[cert]),
                     sign(h[cert]),sign(k[cert])))
    assert len(witnesses)==11
    print("PASS B. Eleven possible partners all fail, cross component indices",*witnesses)

def main():
    if sys.argv[1:] not in ([],['--emit']):
        raise SystemExit('Usage: python3 -E -B code/rigid44.py [--emit]')
    comparisons=[]
    candidates=[]
    coverage()
    # Class A demands an extra collinearity 245 among the diagonal points.
    P=vectors(B,Y,S)
    assert absolute(dot(cross(P[2],P[4]),P[5]))==(2,)
    print('REJECT A. Diagonal points have determinant of absolute value 2.')
    for case,excluded in ((B,[-1,0,1]),(C,[-1,0,1]),(D,[0,1])):
        for t in excluded:
            P=vectors(case,trim([t]),U)
            assert any(not dot(cross(P[i],P[j]),P[k]) for i,j,k in TRIPLES
                       if (i,j,k) not in triples(case))
    print('REJECT all excluded finite endpoints by extra triples or coincidences.')
    assert sign((1,-1,1)) is None and sign(())==0 and sign((0,-1,-1))==-1
    print('REJECT using a mixed coefficient list as direct proof of strict sign.')
    for case,intervals in [(B,[bins[2]]),(C,bins),(D,[neg_bin,*bins[2:]])]:
        for tag,p,q in intervals:
            P=vectors(case,p,q)
            G=equations(P,case)
            counts,used,bad=scales(G,case,tag,comparisons)
            print("PASS",('B' if case==B else 'C' if case==C else 'D'),tag,
                  'component sizes',*sorted(counts.values()),'strict comparisons',bad)
            if case==B:
                assert not bad and sorted(counts.values())==[20,50]
                partners(P,used,candidates)
            else:
                assert bad
    assert len(comparisons)==134 and len(candidates)==11
    certificate('comparisons','case interval path1 path2 numerator1 denominator1 numerator2 denominator2 discrepancy sign',comparisons)
    certificate('partners','root0 root1 vertex path component coefficient0 coefficient1 sign0 sign1',candidates)
    print('PASS 7-triple, 44-chamber equality excluded for real directions. See accompanying proof.')

if __name__=='__main__':
    main()
