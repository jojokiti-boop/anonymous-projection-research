#!/usr/bin/env python3
"""Independent integer read-back for 8D22. No imports from the other scripts.
Recheck the printed rank, graph, layer and slice numbers. Take the vector
candidate list as input, independently recomputing its caps and winners.
Run from any directory with Python 3.10+ and optimization disabled.
"""
import csv
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import re

if not __debug__:raise RuntimeError("omit -O")
root=Path(__file__).resolve().parents[1]
def rows(name):
    with (root/'data'/(name+'.csv')).open(encoding='ascii',newline='') as stream:
        return list(csv.DictReader(stream))

def nums(s):return tuple(map(int,s.split()))
def compact(seq):return ','.join(str(i) for i in seq)
def amp(seq):return '&'.join(str(i) for i in seq)
def par(seq):return '('+compact(seq)+')'
def runs(seq):
    return par([str(x)+('^'+str(seq.count(x)) if seq.count(x)>1 else '') for x in sorted(set(seq))])

# A bit with half-period b contributes b ones per cycle, then a partial cycle.
F=[sum((u//(2*b))*b+max(0,u%(2*b)-b) for b in [1,2,4,8,16,32]) for u in range(45)]
assert all(2*F[u]<=5*u for u in range(1,43))
assert 2*F[44]>5*44  # the centered-dimension bound in the paper matters

# Find the integer interval directly from the unsquared lower bound and the
# scalar Gram inequality, without using a floor or a root routine.
R=range(5,22)
scalar={r:[s for s in range(1,r+F[r]+1)
           if 0<8*r-2*s and (8*r-2*s)**2<=8*r*14] for r in R}
assert all(r+F[r]<4*r for r in R)
pairs=[(r,s) for r in R for s in scalar[r]]
assert len(pairs)==55
lo=[v[0] for v in scalar.values()]
hi=[v[-1] for v in scalar.values()]
assert all(scalar[r]==list(range(a,b+1)) for r,a,b in zip(R,lo,hi))
firstq=[s-3*r+8 for r,s in zip(R,lo)]
firste=[4*r-15-s for r,s in zip(R,lo)]

# Smaller planar parameters for the layer proof.
layers=[]
for p,n in ((6,7),(7,11)):
    assert all(2*F[u]<(p-2)*u for u in range(1,2*n+1))
    rr=[r for r in range(1,n) if 2*r-1>=p]
    xs=[]
    for r in rr:
        t=(p-2)*r-2*F[r]
        assert t>0
        xs.append(t*t-p*(n-p)*r)
    assert min(xs)>0
    layers.append((p,rr,xs))
layer_sizes=(5,6,8,12)
assert all((9-p)*a>22 for p,a in enumerate(layer_sizes,4))

# Through nine edges it suffices to check graphs on at most six vertices:
# for higher non-isolated counts a minimum positive degree is one or two.
# Induction checks that the six-vertex maxima respect both deletion bounds.
edges=list(combinations(range(6),2))
masks=[sum(1<<edges.index(e) for e in combinations(t,2)) for t in combinations(range(6),3)]
tri=[0]*10
for mask in range(1<<15):
    e=mask.bit_count()
    if e<=9:
        tri[e]=max(tri[e],sum(mask&t==t for t in masks))
for e in range(1,10):
    assert tri[e]>=tri[e-1]
    if e>=3:assert tri[e]>=tri[e-2]+1
assert tri==[0,0,0,1,1,2,4,4,5,7]

def four_upper(r,s):
    return (2*(s-r+10))//3 + F[r-15]
assert all(F[a+1]+F[b+1]<=F[a+b+1] for a in range(6) for b in range(6-a))
four=[(r,s) for r,s in pairs if r>=16 and four_upper(r,s)>=s-r]
assert four==[(21,60),(21,61),(21,62)]
for r,s in four:
    M=s-r-F[r-15]
    hi2=s-M-2*((M+3)//4)
    if s>=61:assert hi2==10<r-10
    else:assert hi2==12 and 2*r-2*hi2==18

# Check each candidate scalar case using all allowable face counts, including
# larger m, even when the displayed estimate on the maximal e is negative.
without={}
for r,s in pairs:
    for m in range(6,r):
        for e in range(min(comb(m,2),r-1-m)+1):
            q=r-1-m-e
            if m+2*e+3*q<s-r:continue
            assert e<=9
            if q<=tri[e]:without.setdefault((r,s),[]).append((m,e,q))
assert list(without)==[(16,43),(17,47),(18,50),(19,53),(20,57),(21,60)]
def w14(r,s):return 14*22*r-(8*r-2*s)**2
parity=[]
for r,s in without:
    t=8*r-2*s
    # Minimize the positive-part square sum by a direct sum dynamic program.
    states={0:0}
    for _ in range(8):
        nxt={}
        for b in range(2-r,r,2):
            for old,cost in states.items():
                nxt[old+b]=min(nxt.get(old+b,10**6),cost+max(0,b)**2)
        states=nxt
    if 14*states[t]>w14(r,s):parity.append((r,s,states[t]))
assert parity==[(16,43,228),(19,53,272)]
cases=[x for x in without if x not in [v[:2] for v in parity]]
assert all(len(without[x])==1 for x in cases)
for (r,s),profile in ((x,without[x][0]) for x in cases):
    m,e,q=profile
    assert m==6 and m+2*e+3*q==s-r
    if r==17:assert s-6*7==5<r-10
    if r==18:assert s-6*7==8 and 2*r-2*8==20
    if r>=20:
        a=8*r-2*s-3*(r-18)
        assert 14*a*a>5*w14(r,s)
for r,s,t,h,c in [(21,60,18,9,5),(18,50,20,10,4)]:
    z=8*r-2*s
    b=2*c*z+2*(h-c)*t-2*h*h-6*c*c
    assert b==(312 if r==21 else 296) and 14*b>w14(r,s)

# Build the raw upper bounds from smaller sizes by adding one variable. D
# is computed by an unbounded knapsack over allowed slice sizes.
@cache
def D(a,t):
    v=[0]+[-100000]*t
    for i in range(1,min(a,t)+1):
        for j in range(i,t+1):
            v[j]=max(v[j],v[j-i]+F[i])
    return v[t]
B={(1,0):0}
for a in range(1,21):
    for h in range(a):
        if (a,h) not in B:continue
        for n in range(a+1,22):
            e=n-a
            v=B[a,h]+e+D(a,e)
            if e*(h+1)<=v:
                B[n,h+1]=max(B.get((n,h+1),-1),v)
assert [(int(d['size']),int(d['active']),d['raw_upper']) for d in rows('support')]==[
    (n,k,str(B.get((n,k),''))) for n in range(1,22) for k in range(n)]
assert [e for e in range(1,8) if F[8-e]+e+D(8-e,e)>=F[8]]==[4]
assert F[12]+4+F[4]==28 and F[8]+4+F[4]==20 and D(3,4)<4

# Re-optimize the capped frequencies from the CSV vector candidates. Each
# layer of the sum of minima contributes the smaller of two threshold counts.
candidates=defaultdict(set)
for d in rows('vectors'):
    r,k,v=int(d['size']),int(d['active']),nums(d['frequencies'])
    assert int(d['minimum'])==scalar[r][0]-r<=sum(v)==int(d['raw'])<=B[r,k]
    assert 4<=k<=6 and len(v)==k and min(v)>0 and v==tuple(sorted(v))
    assert v not in candidates[r,k]
    candidates[r,k].add(v)
nv=sum(map(len,candidates.values()))
assert nv==565
@cache
def height(x):return tuple(sum(t>=j for t in x) for j in range(1,max(x)+1))
def score(c,v):return sum(min(x,y) for x,y in zip(height(c),height(v)))
caps_table=rows('vector_caps')
assert len(caps_table)==1021
assert [(d['R'],d['S'],d['ranks']) for d in caps_table]==[
    (d['R'],d['S'],d['profile']) for d in rows('gram_survivors')]
passers=[]
high=defaultdict(list)
for d in caps_table:
    r,s,p=int(d['R']),int(d['S']),nums(d['ranks'])
    assert int(d['required'])==s-r
    more=max((B[r,k]-k+6 for k in range(7,r) if (r,k) in B),default=-1)
    assert more<s-r and d['k7plus']==(str(more) if more>=0 else '')
    for k in (4,5,6):
        c=(p[0],)+p[7-k:6]
        val=d['upper'+str(k)]
        v=d['vector'+str(k)]
        if not candidates[r,k]:
            assert not val and not v
            continue
        scores={x:score(c,x) for x in candidates[r,k]}
        assert int(val)==max(scores.values())==scores[nums(v)]
        high[r,s,k].append(int(val))
        for x,t in sorted(scores.items()):
            if t>=s-r:passers.append((r,s,p,k,x))
assert passers==[(int(d['R']),int(d['S']),nums(d['ranks']),int(d['active']),nums(d['frequencies']))
                 for d in rows('vector_pass')]
assert [(r,s,k) for r,s,p,k,x in passers]==[(5,9,4),(6,12,4),(16,44,5)]
last=[(r,s,s-r,*(max(high[r,s,k]) for k in (4,5,6))) for r,s in pairs if r>=20]


def normalized(s):
    # TeX control spaces, spaces and newlines do not change these numbers.
    return re.sub(r'\s+', '', re.sub(r'(?<!\\)\\ ', '',s))
def check_text(raw):
    src=normalized(raw)
    def require(line):
        assert normalized(line) in src,line
    require(compact(F[33:43]))
    require(compact(F[1:23])+r'.\]')
    require(r'$'+compact(layer_sizes)+r'$')
    for p,rr,xs in layers:
        require(amp([p,str(rr[0])+r',\ldots,'+str(rr[-1]),compact(xs)]))
    for p,a in enumerate(layer_sizes,4):
        require('$'+str(9-p)+r'\cdot'+str(a)+'$')
    require(r'$58-2\cdot5=48$')
    rankrows=[label+'&'+amp(x) for label,x in zip(
        ('$R$','$L_R$','$R+F(R)$','$q_0$','$e_0$'),(R,lo,hi,firstq,firste))]
    require(r'\toprule'+rankrows[0]+r'\\\midrule'+r'\\'.join(rankrows[1:])+r'\\\bottomrule')
    require('$'+compact(F[1:7])+'$')
    minface=[(r,scalar[r][0]) for r in range(16,22)]
    require('A+F(h+1)='+compact(four_upper(r,s) for r,s in minface))
    require('U_*='+compact(s-r for r,s in minface))
    require('$'+compact(four_upper(21,s) for s in scalar[21])+'$')
    require('$'+compact(s-21 for s in scalar[21])+'$')
    require(r'\['+compact(tri)+r'.\]')
    require(r'\['+compact(par(z) for z in without)+r'.\]')
    require('(R,S)&'+amp(par(z) for z in cases)+r'\\\hline'
            +'(m,e,q)&'+amp(par(without[z][0]) for z in cases)+r'.\end{array}')
    for r,s,a in parity:
        require(str(a)+'>'+str(22*r)+'-'+str(8*r-2*s)+'^2/14')
    for s in (r'10b_i-24',r'12b_i-35',r'=312>462-48^2/14',r'=296>396-44^2/14',
              r'40^2/5>440-46^2/14',r'39^2/5>462-48^2/14'):
        require(s)
    require(str(nv)+'distinctvectors')
    require(f'{len(caps_table):,}profiles')
    require(r'\midrule'+r'\\'.join(amp(v) for v in last)+r'\\\bottomrule')
    relaxed=[amp([r,s,runs(p),runs(x)]) for r,s,p,k,x in passers]
    require(r'\hline'+r'\\'.join(relaxed)+r'.\end{array}')
    require(r'28=F(12)+4+F(4)')
    require(r'20=F(8)+4+F(4)')

def main():
    raw=(root/'paper'/'8D22.tex').read_text(encoding='utf-8')
    check_text(raw)
    print('PASS layer counts, digit sums, 10 smaller-rank inequalities and 55 scalar pairs.')
    print('PASS four-face table, six triangle cases, parity exclusions and four exact face counts.')
    print('PASS scalar slice recurrence, 565 candidate rows, caps on 1021 profiles and 3 survivors.')
    print('PASS all eight printed high-rank slice rows and selected arithmetic in the TeX source.')
    for name,source,target in [
        ('seven-direction excess',r'109,\ 120',r'109,\ 119'),
        ('layer product',r'$2\cdot12$',r'$2\cdot11$'),
        ('minimum S',r'$L_R$&9&12&14',r'$L_R$&9&12&15'),
        ('four-face endpoint','39,40,41,41','39,40,41,42'),
        ('lost triangle row',r'(18,50),\ (19,53)',r'(18,50)'),
        ('triple count',r'(6,9,5).',r'(6,9,6).'),
        ('parity tangent',r'12b_i-35',r'12b_i-34'),
        ('missing high-rank row','20&58&38&30&37&37',''),
        ('changed high-rank value','21&61&40&31&38&39','21&61&40&31&38&40'),
        ('changed residual vector','16&44&(4^2,6^6)&(4,6^4)','16&44&(4^2,6^6)&(5,6^4)')]:
        assert source in raw,source
        try:check_text(raw.replace(source,target))
        except AssertionError:print('REJECT in-memory TeX mutation:',name)
        else:raise AssertionError('mutation not rejected: '+name)

if __name__=='__main__':main()

