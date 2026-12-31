#!/usr/bin/env python3
"""Nested integer-exponent slices. No use of the three-dimensional lemma."""
from functools import cache
from itertools import permutations
from collections import Counter
import csv
from math import isqrt
import io,sys
from pathlib import Path
if not __debug__:raise RuntimeError('omit -O')
data=Path(__file__).resolve().parents[1]/'data'
def publish(name,header,rows):
    target=data/(name+'.csv')
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    b=buf.getvalue().encode('ascii')
    if sys.argv[1:]==['--emit']:target.write_bytes(b)
    assert b==target.read_bytes(),name
    print('PASS',name,len(rows),'records')
def pack(v):return ' '.join(map(str,v))
F=[sum(i.bit_count() for i in range(t)) for t in range(45)]
@cache
def part(t,a):
 if not t:return [()]
 return [(j,)+w for j in range(1,min(t,a)+1) for w in part(t-j,j)]
@cache
def vectors(n,k,t):
 # Sorted support frequencies with total at least t.
 # Select one least frequency e. All other unit terms survive in the zero slice.
 # The remaining positive slice sizes ps decrease weakly and sum to e.
 if k==0:return {()} if n==1 and t<=0 else set()
 if k==1:return {(n-1,)} if n>1 and t<=n-1 else set()
 if n<=k or t>F[n]:return set()
 res=set()
 for e in range(1,min(n-k,F[n]//k)+1):
  v=n-e
  for ps in part(e,v):
   low=max(t,k*e)-e
   if low>F[v]+sum(F[j] for j in ps):continue
   for w in vectors(v,k-1,max(low-sum(F[j] for j in ps),k-1)):
    def inner(m,y,a,ns):
     # Carry the last slice size, its aligned frequencies, their running sum
     # and the ordered sizes still to be added. Actual containment implies
     # both the lower and upper bounds on successive frequency differences.
     if not ns:
      if min(a)>=e and sum(a)>=low:res.add((e,)+tuple(sorted(a)))
      return
     h=ns[0]
     rest=ns[1:]
     goal=low-sum(a)-sum(F[i] for i in rest)
     for f in positive(h,k-1,max(0,goal)):
      if all(0<=g-l<=m-h for g,l in zip(y,f)):
       inner(h,f,tuple(g+l for g,l in zip(a,f)),rest)
    inner(v,w,w,ps)
 return res
@cache
def positive(n,k,goal):
 return set(h for j in range(min(k,n-1)+1) for w in vectors(n,j,goal) for h in permutations((0,)*(k-j)+w))
@cache
def raw(n,k):
    if not k:return 0 if n==1 else -1
    if k>=n:return -1
    upper=[]
    for e in range(1,n-k+1):
        b=raw(n-e,k-1)
        if b<0:continue
        d=e+max(sum(F[h] for h in w) for w in part(e,n-e))
        if k*e<=b+d:upper.append(b+d)
    return max(upper,default=-1)
def cap(p,k):
    return {4:(p[0],*p[3:6]),5:(p[0],*p[2:6]),6:p[:6]}[k]
def cap_greedy(f,c):
    return sum(map(min,f,c))
def exact16():
    assert [w for w in part(4,12) if sum(F[i] for i in w)==4]==[(4,)]
    a=vectors(12,4,20)
    b=positive(4,4,4)
    admissible=[(x,y) for x in a for y in b if tuple(i+j for i,j in zip(x,y))==(6,6,6,6)]
    assert admissible==[((4,4,6,6),(2,2,0,0))]
    assert vectors(8,3,12)=={(4,4,4)}
    assert (4,6,6,6,6) in vectors(16,5,28)
    print('REJECT joint realization of (4,6,6,6,6). The mandatory pair is absent in the zero slice.')
def main():
    ranks=[]; high=[]; caps=[]; survivors=[]
    for n in range(1,22):
        for k in range(n):
            b=raw(n,k)
            assert b<=F[n]
            ranks.append([n,k,b if b>=0 else ''])
        if n<5:continue
        t=3*n-isqrt(28*n)
        for k in range(4,min(7,n)):
            for f in sorted(vectors(n,k,t)):
                assert f==tuple(sorted(f)) and 0<min(f) and t<=sum(f)<=raw(n,k)
                high.append([n,k,t,pack(f),sum(f)])
    publish('support','size active raw_upper',ranks)
    publish('vectors','size active minimum frequencies raw',high)
    with (data/'gram_survivors.csv').open(encoding='ascii') as h:
        for z in csv.DictReader(h):
            r,s=int(z['R']),int(z['S'])
            p=tuple(map(int,z['profile'].split()))
            t=3*r-isqrt(28*r)
            u=s-r
            upper=max((raw(r,k)-(k-6) for k in range(7,r)),default=-1)
            assert upper<u
            row=[r,s,pack(p),u,upper if upper>=0 else '']
            for k in range(4,7):
                a=cap(p,k)
                v=vectors(r,k,t)
                assert not v or k<r
                val,w=max(((cap_greedy(f,a),f) for f in v),default=(-1,()))
                row+=([val,pack(w)] if w else ['', ''])
                for f in sorted(v):
                    if cap_greedy(f,a)>=u:
                        survivors.append([r,s,pack(p),k,pack(f)])
            caps.append(row)
    assert len(caps)==1021
    assert survivors==[[5,9,'1 1 1 1 1 1 1 2',4,'1 1 1 1'],
                        [6,12,'1 1 1 1 2 2 2 2',4,'1 1 2 2'],
                        [16,44,'4 4 6 6 6 6 6 6',5,'4 6 6 6 6']]
    publish('vector_caps','R S ranks required k7plus upper4 vector4 upper5 vector5 upper6 vector6',caps)
    publish('vector_pass','R S ranks active frequencies',survivors)
    print('PASS no assumption that six slope derivatives are active. All k >= 7 excluded after charging auxiliaries.')
    for row in survivors:print('RELAXED',*row)
    exact16()
    for r in (20,21):
        for s in range(4*r-isqrt(28*r),r+F[r]+1):
            best=[max([y[j] for y in caps if y[:2]==[r,s] and y[j]!=''],default=-1) for j in (5,7,9)]
            print('R S U and k=4,5,6 upper values',r,s,s-r,*best)
    print('Two small cases require the separate mathematical arguments.')
if __name__=='__main__':main()

