#!/usr/bin/env python3
"""Independent arithmetic and coverage audit. No imports from the other scripts."""
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb, isqrt
from fractions import Fraction as Q
from pathlib import Path
import csv, re
if not __debug__: raise RuntimeError("run without -O")
root=Path(__file__).resolve().parents[1]
def rows(name):
    with (root/'data'/(name+'.csv')).open(encoding='ascii',newline='') as h:
        rd=csv.reader(h)
        next(rd)
        yield from rd
def nums(x):
    return tuple(map(int,x.split()))
def plain(x):
    return ' '.join(map(str,x))
def csvnums(x):
    return ','.join(map(str,x)) or '--'

F=[sum(bin(i).count("1") for i in range(n)) for n in range(45)]
assert list(rows("digits"))==[[str(i),str(f),str(5*i-2*f),str(6*i-2*f)] for i,f in enumerate(F)]
def cuts(e):
    for m in range(1<<(e-1)):
        last=total=largest=0
        while m:
            bit=m & -m
            j=bit.bit_length()
            size=j-last
            total+=F[size]
            largest=max(largest,size)
            last=j
            m-=bit
        yield max(largest,e-last),total+F[e-last]
g={}; freq=[]; nc=0
for e in range(1,21):
    best=[0]*(e+1)
    for mx,v in cuts(e):
        best[mx]=max(best[mx],v)
        nc+=21-e
    for R in range(e+1,22):
        d=max(best[:R-e+1])
        g[R,e]=F[R]-F[R-e]-e-d
        assert g[R,e]>=0
        freq.append((R,e,F[R-e],d,g[R,e]))
assert nc==2097130
assert sorted(freq)==[tuple(map(int,row)) for row in rows("frequency")]
print("PASS digits 0..44, 210 deficits, 2097130 composition / size combinations.")
@cache
def allowed(r,b):
    return tuple(j for j in range(1,r) if F[r]-g[r,j]>=b)
def lower(n,r):
    return 4*r-isqrt(2*(n-8)*r) if r<n else None
ranktable=[[str(r)]+[str(lower(n,r) or '-') for n in range(18,23)]+[str(r+F[r])] for r in range(5,22)]
assert list(rows("ranks"))==ranktable
def admissible(n):
    return [(r,s) for r in range(5,n) for s in range(lower(n,r),r+F[r]+1)]
assert [len(admissible(n)) for n in (18,19,20,21,22)]==[6,16,26,42,55]
pairs=admissible(22)
pairdata=[]; proof=[]; grouped=[]
for r,s in pairs:
    u=s-r; loss=F[r]-u; t=8*r-2*s; w=22*r-Q(t*t,14)
    assert t>0 and w>=0
    A=allowed(r,u)
    # A joint budget exists iff some B works.
    d=sorted({a for B in range(u,F[r]+1) for a in allowed(r,B) if a<=s//8+B-u})
    pairdata.append(list(map(str,[r,s,t,w,F[r],loss,plain(A),plain(d)])))
assert pairdata==list(rows('pairs'))
print('PASS 6 / 16 / 26 / 42 / 55 rank-sum pairs and minimum-priority sets.')
def counts(r,s,sorted_only):
    # Coefficients of a product of geometric series or a power of a polynomial.
    a=[[0]*(s+1) for _ in range(9)]
    a[0][0]=1
    def add(j,i):
        for x in range(i,s+1):a[j][x]+=a[j-1][x-i]
    if sorted_only:
        for i in range(1,r):
            for j in range(1,9):add(j,i)
    else:
        for j in range(1,9):
            for i in range(1,r):add(j,i)
    return a[8][s]
def opts(r,s,step):
    u=s-r
    for B in (range(u,F[r]+1) if step==2 else [F[r]]):
        yield (0,)+allowed(r,B if step==2 else u),B-u,B if step else 8*(r-1)
def maximum(r,s,p,step,witness):
    # All attainable (raw,capped) pairs, no dominance choices.
    best=-1; yes=False
    assert len(witness)==8
    h=sum(witness); c=sum(map(min,witness,p))
    for aa,L,M in opts(r,s,step):
        poss={(0,0)}
        for j in p:
            poss={(x+e,y+min(j,e)) for x,y in poss for e in aa
                  if x+e<=M and x-y+max(0,e-j)<=L}
        best=max(best,max(y for x,y in poss))
        if h<=M and h-c<=L and set(witness)<=set(aa):
            yes=True
            assert (h,c) in poss
    assert yes and c==best
    return best
def key(x): return int(x[0]),int(x[1]),nums(x[2])
gram=list(rows("gram_survivors"))
saved={key(x):x for x in gram}
assert len(saved)==len(gram)
seen=set(); stages={i:[0]*8 for i in pairs}
pt=[]; small=[]
for row in rows('profiles'):
    r,s,*v=map(int,row)
    p=tuple(v[:8]);rem=8;mult=1
    assert (r,s) in stages and p==tuple(sorted(p)) and p[0]>0 and p[-1]<r and sum(p)==s
    assert (r,s,p) not in seen
    seen.add((r,s,p))
    for a in Counter(p).values():
        mult*=comb(rem,a);rem-=a
    u=s-r
    pair=all(r-10<=a+b<=r for a,b in combinations(p,2))
    des=all(any(e<=val+F[r]-u for e in allowed(r,u)) for val in set(p))
    b=[r-2*val for val in p]
    gr=14*sum(x*x for x in b if x>0)+sum(b)**2<=308*r
    test=[pair,des,gr]
    passed=[0,0,0]
    if all(test):
        line=saved.pop((r,s,p))
        assert int(line[-1])==u
        for j in range(3):
            opt=maximum(r,s,p,j,nums(line[4+2*j]))
            assert opt==int(line[3+2*j])
            passed[j]=int(opt>=u)
        if passed[0]:
            small.append(line)
            pt.append([str(r),str(s),csvnums(p),str(u),*line[3:9:2]])
    assert v[8:]==[mult,*test,*passed],(r,s,p,v)
    for j,inc in enumerate([mult,1,pair,pair and des,all(test),*passed]):stages[r,s][j]+=inc
assert not saved and small==list(rows('coarse'))
for (r,s),a in stages.items():
    assert a[:2]==[counts(r,s,False),counts(r,s,True)]
assert [list(map(str,[r,s,*stages[r,s]])) for r,s in pairs]==list(rows("counts"))
tot=[sum(x) for x in zip(*stages.values())]
assert tot==[2837702209,313053,5511,4175,1021,691,667,624]
print('PASS unique sorted coverage by generating functions, all 28 pairs, Gram, 3063 maxima and witnesses.')
assert [v for v in small if int(v[-3])>=int(v[-1])]==list(rows("common"))
print("PASS 9 CSVs. Stage totals",*tot)


