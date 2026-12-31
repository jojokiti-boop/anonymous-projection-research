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

F=[sum(bin(i).count("1") for i in range(n)) for n in range(41)]
assert list(rows("digits"))==[[str(i),str(f),str(5*i-2*f)] for i,f in enumerate(F)]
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
for e in range(1,19):
    best=[0]*(e+1)
    for mx,v in cuts(e):
        best[mx]=max(best[mx],v)
        nc+=19-e
    for R in range(e+1,20):
        d=max(best[:R-e+1])
        g[R,e]=F[R]-F[R-e]-e-d
        assert g[R,e]>=0
        freq.append((R,e,F[R-e],d,g[R,e]))
assert nc==524268
assert sorted(freq)==[tuple(map(int,row)) for row in rows("frequency")]
print("PASS digits 0..40, 171 deficits, 524268 composition / size combinations.")
@cache
def allowed(r,b):
    return tuple(j for j in range(1,r) if F[r]-g[r,j]>=b)
def lower(n,r):
    return 4*r-isqrt(2*(n-8)*r) if r<n else None
ranktable=[[str(r)]+[str(lower(n,r) or '-') for n in range(18,21)]+[str(r+F[r])] for r in range(5,20)]
assert list(rows("ranks"))==ranktable
def admissible(n):
    return [(r,s) for r in range(5,n) for s in range(lower(n,r),r+F[r]+1)]
assert [len(admissible(n)) for n in (18,19,20)]==[6,16,26]
pairs=admissible(20)
pairdata=[]; proof=[]; grouped=[]
for r,s in pairs:
    u=s-r; loss=F[r]-u; t=8*r-2*s; w=20*r-Q(t*t,12)
    assert t>0 and w>=0
    A=allowed(r,u)
    # A joint budget exists iff some B works.
    d=sorted({a for B in range(u,F[r]+1) for a in allowed(r,B) if a<=s//8+B-u})
    if not d: label='designated';txt='Excluded'
    elif r==5:
        assert u>4 and (1+8)>2*(5-1)
        label='jets';txt='First derivatives'
    elif r in (6,11):
        aa,bb=(6,-8) if r==6 else (8,-15)
        assert all(max(0,r-2*j)**2>=aa*(r-2*j)+bb for j in range(1,r))
        assert aa*t+8*bb>w
        label='parity';txt='Parity'
    else:
        label='slice';txt='Slice or cycle' if (r,s)==(19,55) else 'Slice'
        for e in d:
            lo=min(B for B in range(u,F[r]+1) if e in allowed(r,B) and e<=s//8+B-u)
            z=r-e; Z=lo-e-F[e]
            v=allowed(z,Z)
            assert 0<Z<=F[z]
            if len(v)==1:
                assert (z,v[0]) in ((8,4),(15,7),(16,8))
                k=F[z]//v[0]; q=lo-e;source='support'
                assert (Z+v[0]-1)//v[0]==k
            elif z in (17,18):
                assert Z==F[z] and lo==u and lo==F[z]+e+F[e]
                assert v[0]==z-16 and min(v[1:])==8 and 3*max(v)<Z
                assert Z-v[0]-F[v[0]]==32 and allowed(16,32)==(8,)
                k,q,source=4,32,'four large in residual'
            else:
                assert (r,s,e,lo)==(17,48,8,33) and allowed(r,lo)==(1,8,9)
                assert lo==F[r] and u+e-s//8==lo and 9*3+5<lo
                k,q,source=3,24,'three other eights'
            x=k*r-2*q
            h=Q(t*t,8)+Q((8*x-k*t)**2,8*k*(8-k))
            assert 0<=8*x<k*t and h>w
            proof.append(list(map(str,[r,s,e,lo,z,Z,k,q,x,h,w,h-w,source])))
    pairdata.append(list(map(str,[r,s,t,w,F[r],loss,plain(A),plain(d),label])))
    grouped.append([str(r),str(s),str(loss),csvnums(A),csvnums(d),txt])
assert pairdata==list(rows('pairs')) and proof==list(rows('proof')) and len(proof)==18
print('PASS 6 / 16 / 26 rank-sum pairs, 18 residual branches, smallest gap',min(Q(z[-2]) for z in proof))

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
    pair=all(r-9<=a+b<=r for a,b in combinations(p,2))
    des=all(any(e<=val+F[r]-u for e in allowed(r,u)) for val in set(p))
    b=[r-2*val for val in p]
    gr=12*sum(x*x for x in b if x>0)+sum(b)**2<=240*r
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
assert not saved and small==list(rows('thirteen'))
for (r,s),a in stages.items():
    assert a[:2]==[counts(r,s,False),counts(r,s,True)]
assert [list(map(str,[r,s,*stages[r,s]])) for r,s in pairs]==list(rows("counts"))
tot=[sum(x) for x in zip(*stages.values())]+[0]
assert tot==[709794773,90210,1727,787,109,13,7,6,0]
print('PASS unique sorted coverage by generating functions, all 28 pairs, Gram, 327 maxima and witnesses.')
print('Stage totals',*tot[:-1],'/ ordinary exclusions leave zero.')


def checkprint(source):
    tables=[[[cell.strip() for cell in row.strip().split('&')] for row in block.split(r'\\') if row.strip()]
            for block in re.findall(r'\\midrule(.*?)\\bottomrule',source,re.S)]
    a,b,c,d,e,f=tables
    assert [line[0] for line in a]==[r'$l_{18}$',r'$l_{19}$',r'$l_{20}$',r'$R+F(R)$']
    assert [line[1:] for line in a]==[[row[j] if row[j]!='-' else '--' for row in ranktable] for j in range(1,5)]
    out=[]
    for r,s,l,A,D,reason in b:
        for S,L in zip(s.split(','),l.split(','),strict=True):
            out.append([r,S,L,A,D,reason])
    assert out==grouped
    assert c==[v[:-1] for v in proof]
    assert [line[1] for line in d]==[format(v,',') for v in tot]
    assert e==sorted(pt,key=lambda z:(int(z[0]),int(z[1]),tuple(map(int,z[2].split(",")))))
    assert f==[[str(u)]+[str(g[u,i]) if i<u else '' for i in range(1,19)] for u in range(2,20)]
source=(root/'paper'/'8D20.tex').read_text(encoding='utf-8')
checkprint(source)
print('PASS six printed TeX tables, including grouped rows and blank cells.')
def reject(text,why):
    try:checkprint(text)
    except (AssertionError,ValueError):
        print('REJECT as expected:',why)
        return
    raise AssertionError('accepted: '+why)
reject(source.replace('1337/15','1336/15'),'incorrect gap')
reject(re.sub(r'^16&45&8&32&.*$','',source,flags=re.M),'missing frequency-eight branch')
reject(source.replace('709,794,773','709,794,774'),'incorrect coverage')
reject(source.replace('6,6,7,7,7,7,7,8','6,6,7,7,7,7,8,8'),'altered profile')
reject(source.replace('19 & 1 & 1 & 0 &','19 & 1 & 1 & 1 &'),'altered deficit')

