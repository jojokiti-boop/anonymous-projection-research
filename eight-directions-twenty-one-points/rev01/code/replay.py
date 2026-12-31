#!/usr/bin/env python3
"""Independent bottom-up certificate replay, TeX read-back and mutations."""
import csv,io,re
from itertools import combinations
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("omit -O")
root=Path(__file__).resolve().parents[1]
def load(name):
    with (root/'data'/(name+'.csv')).open(encoding='ascii') as f:
        return list(csv.reader(f))[1:]
def row(*a):
    return [str(v) if v is not None else '' for v in a]
F=[0]
for j in range(42):F.append(F[-1]+bin(j).count('1'))
layers=[]
for p,n in [(6,7),(7,10)]:
    assert min((p-2)*j-2*F[j] for j in range(1,2*n+1))>0
    for r in range(1,n):
        if 2*r-1<p:continue
        t=(p-2)*r-2*F[r]
        y=p*(n-p)*r
        assert t>0 and t>isqrt(y)
        layers.append(row(p,n,r,F[r],t,t*t,y,t*t-y))
assert layers==load('layers')
# Maximize by nonincreasing partitions. Record the complete set of possible charges.
def sums(t,a):
    if not t:yield 0
    for i in range(min(t,a),0,-1):
        for h in sums(t-i,i):yield F[i]+h
charges={(n,e):set(e+d for d in sums(e,n-e)) for n in range(2,21) for e in range(1,n)}
def grid():
    # fixed number of variables first. Adjoin one, allowing all actual
    # support losses no greater than the slice bound for that frequency.
    B={(1,0):0}
    edges={}
    for k in range(1,20):
        for v in range(1,21):
            if (v,k-1) not in B:continue
            for n in range(v+1,21):
                e=n-v
                h=max(charges[n,e])
                z=B[v,k-1]+h
                if e<=z//k:
                    edges.setdefault((n,k),[]).append((v,h))
                    B[n,k]=max(z,B.get((n,k),0))
    return B,edges
B,E=grid()
support=[]
for n in range(1,21):
    for k in range(n):
        ok=sorted(n-v for v,c in E.get((n,k),[]))
        support.append(row(n,k,B.get((n,k)),' '.join(map(str,ok))))
assert support==load('support')
states=[];branches=[];answers=[];graph=[]
tri=[0,0,0,1,1,2,4,4]
for R in range(5,21):
    for S in range(1,4*R+1):
        if S>R+F[R] or (8*R-2*S)**2>104*R:continue
        u=S-R;A=(u+9)-(u+11)//3
        C={}
        for n in range(5,R+1):
            C[n,4]=min(B[n,4],A)
            for k in range(4,n):
                if k>4:
                    candidates=[]
                    for v in range(n-1,k-1,-1):
                        e=n-v;h=max(charges[n,e])
                        admissible=(v,h) in E[n,k]
                        b=B[v,k-1]; c=C[v,k-1]
                        x=c+h if admissible else None
                        if admissible:candidates.append(x)
                        branches.append(row(R,S,n,k,e,v,b,h,b+h,e*k,int(admissible),c,x))
                    C[n,k]=max(candidates)
                states.append(row(R,S,n,k,A,B[n,k],C[n,k]))
        b=max((B[R,k] for k in range(6,R)),default=None)
        c=max((C[R,k] for k in range(6,R)),default=None)
        assert c is None or u-c>0
        answers.append(row(R,S,u,A,b,c,u-c if c is not None else None))
        q=u-2*(R-1)+6;e=R-7-q
        assert R<16 or A+F[R-15]<u
        reason='edge count' if e<0 else 'triangle count' if tri[e]<q else 'parity'
        if reason=='parity':
            assert (R,S)==(17,47)
            assert all(max(0,z)**2>=12*z-35 for z in range(2-R,R,2))
            assert 12*(8*R-2*S)-35*8>21*R-Q((8*R-2*S)**2,13)
        graph.append(row(R,S,u,A+F[R-15] if R>=16 else None,q,e,tri[e] if e>=0 else None,reason))
for name,a in [('states',states),('branches',branches),('residual',answers),('graph_proof',graph)]:
    assert a==load(name),name
print('PASS separate partition replay. States',len(states),'branches',len(branches),'cases',len(answers))
# Independent comparison using each quadratic piece at the claimed optimum.
full=load('cycles'); summaries=load('cycles_max')
assert len(full)==len({x[0] for x in full})==165
for a in full:
    p=tuple(map(int,a[0].split()))
    assert p==tuple(sorted(p)) and sum(p)==21 and min(p)>=2
    k,m,C0,D0=map(int,a[1:5])
    assert len(p)==k and p.count(2)==m
    for nu,at in [(0,5),(1,10)]:
        b2=Q(a[at]);h=int(a[at+1])
        # j-beta*j*(j-1) increases until 4*j^2*b2 exceeds one.
        js=[sum(4*j*j*b2<1 for j in range(s)) for s in p]
        C=sum(js)
        D=8*(21-k)-sum(j*(j-1) for j in js)
        assert (C,D)==(C0,D0) and b2==Q(21-k-nu,4*D) and h==D*(21-k-nu)
        assert list(map(int,a[at+2:at+5]))==[int(isqrt(h)+C<g) for g in [52,50,48]]
for k,ct,m,c,h1,h2 in (map(int,x) for x in summaries):
    group=[a for a in full if int(a[1])==k]
    assert ct==len(group) and m==min(int(a[2]) for a in group)
    for a in group:
        for h,pos in [(h1,6),(h2,11)]:
            # c + sqrt(h) >= c' + sqrt(h') with c >= c'
            delta=c-int(a[3])
            assert delta>=0
            x=int(a[pos])-h-delta**2
            assert x<=0 or x*x<=4*delta**2*h
print('PASS 330 scalar optima and both columns of the per-count maxima.')
def compare(source):
    tables=[[[cell.strip() for cell in r.strip().split('&')] for r in block.split(r'\\') if r.strip()]
            for block in re.findall(r'\\midrule(.*?)\\bottomrule',source,re.S)]
    a,b,c,d,e=tables
    m=[4*r-isqrt(26*r) for r in range(5,21)]
    assert [list(map(int,z[1:])) for z in a]==[m,[r+F[r] for r in range(5,21)],
                [s-3*r+8 for r,s in enumerate(m,5)],[4*r-15-s for r,s in enumerate(m,5)]]
    assert b+c==[[s or '--' for s in v] for v in answers]
    signs=load('signs')
    assert d==[row(r,s,len(g),sum(int(z[4])>0 for z in g)) for r,s in [(19,54),(19,55),(19,56),(20,58),(20,59),(20,60)]
                if (g:=[a for a in signs if a[:2]==row(r,s)])]
    assert [int(z[1].replace(',','')) for z in e]==[sum(map(int,col)) for col in list(zip(*load('counts')))[2:]]+[0]
    for p in (6,7):
        assert r',\ '.join(a[-1] for a in layers if a[0]==str(p)) in source
    for nu in [0,1]:
        assert '&'.join('21+'+r'\sqrt{'+str(a[4+nu])+'}' for a in summaries[-4:]) in source
    for x in [r'137\,846\,528\,820',r'274\,877\,906\,944',r'7\,390\,278',r'12 b_i-35',r'951/20']:
        assert x in source
text=(root/'paper'/'8D21.tex').read_text()
compare(text)
print('PASS printed rank, residual, sign, census, layer and cycle numbers and selected constants.')
for a,b in [('20&58&38&31&38&37&1','20&58&38&31&38&38&0'),('19&56&37&30&36&34&3',''),
            ('1,501,817,006','1,501,817,005'),('12 b_i-35','10 b_i-24'),
            ('21+'+r'\sqrt{910}','21+'+r'\sqrt{980}'),('19&55&10&4','19&55&10&3')]:
    assert a in text
    try:compare(text.replace(a,b))
    except (AssertionError,ValueError):
        print('REJECT altered TeX value or omitted row',a)
    else:raise AssertionError('bad value accepted')

# Recheck sign masks as integer thresholds over all 165 rows.
# Compute the maximum floored envelope, grouped by minimum cycle count.
from functools import cache
@cache
def threshold(lower,nu):
    return max([int(d[3])+isqrt(int(d[6+5*nu])) for d in full if int(d[1])>=lower],default=-1)
def sign_audit(r,s,p,q):
    T=r*8-s*2
    if r==19:
        lower={i:T+2*q.count(i) for i in '01'}
        if max(lower.values())>8+isqrt(20*104):return False
    for j in range(8):
        for i in range(j):
            v=int(q[i]!=q[j])
            m=21-p[i]-p[j]-v
            if r==20:
                if T+8>threshold(m,0):return False
            else:
                if v and T+8>threshold(m,1):return False
                if max(lower[q[i]],lower[q[j]])>threshold(m,0):return False
    return True
def masks():
    count=good=rows=0
    inputs=[[x[0],x[1],x[2]] for x in load('common') if int(x[0])>=19]
    signs=load('signs')
    assert [v[:3] for v in signs]==inputs
    for r,s,p,t,n,words in signs:
        seq=[format(j,'08b') for j in range(128 if int(r)==19 else 1)]
        want=[q for q in seq if sign_audit(int(r),int(s),list(map(int,p.split())),q)]
        assert len(seq)==int(t) and int(n)==len(want) and words.split()==want
        count+=len(seq)
        good+=bool(want)
        rows+=1
    assert (rows,count,good)==(127,3048,64)
    print('PASS independent sign replay using all cycle types.',rows,'profiles,',count,'words,',good,'profiles left.')
masks()
