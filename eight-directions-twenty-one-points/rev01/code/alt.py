#!/usr/bin/env python3
"""Exact arithmetic for alt.md, Python 3.10+. No imports from other checks."""
from itertools import combinations, combinations_with_replacement
from math import comb
if not __debug__: raise RuntimeError('run without -O')

def F(n):return sum(bin(i).count('1') for i in range(n))
def T(r,s):return 8*r-2*s
def W(r,s):return 273*r-T(r,s)**2  # scaled by 13
def bound(r,s,c):
    return 2*c*T(r,s)-8*(c*c-(r-c)%2)
def strict(r,s,low):
    assert 13*low>W(r,s),(r,s,low,W(r,s))
def group(r,s,k,q,a,d):
    assert 0<a<=d
    x=k*r-2*q
    return 2*d*T(r,s)-2*(d-a)*x-k*(a*a-(a-r)%2)-(8-k)*(d*d-(d-r)%2)

pairs=[(r,s) for r in range(5,21) for s in range(8,r+F(r)+1)
       if T(r,s)**2<=104*r]
assert len(pairs)==42 and all(T(r,s)>0 for r,s in pairs)
print('PASS 42 scalar pairs')
for r in range(5,21):
    for c in range(1,10):
        for b in range(2-r,r,2):
            gap=max(0,b)**2-(2*c*b-c*c+(r-c)%2)
            assert gap>=0
            if c>=3 and (r-c)%2 and b not in (c-1,c+1):assert gap>=8
            if not (r-c)%2 and c>=2 and b!=c:assert gap>=4

for r,s,c,low,z in [(9,21,4,120,1557),(14,37,5,188,2378),(17,47,6,224,2877)]:
    assert W(r,s)==z and bound(r,s,c)==low
    strict(r,s,low)
    pairs.remove((r,s))
forced={}
for r,s,c,low,z,v,x,y in [
    (6,12,3,80,1062,4,1,2),
    (7,15,4,88,1235,1,1,2),
    (10,24,4,128,1706,8,3,3),
    (13,34,4,168,2253,6,4,5),
    (16,44,5,208,2768,4,5,6),
    (19,54,6,248,3251,2,6,7)]:
    assert W(r,s)==z and bound(r,s,c)==low
    strict(r,s,low+(8 if (r-c)%2 else 4))
    vals=[p for p in range(1,r) if abs(r-2*p-c)==(r-c)%2]
    feasible=[p for p in combinations_with_replacement(vals,8) if sum(p)==s]
    assert feasible==[(x,)*v+(y,)*(8-v)]
    forced[r,s]=feasible[0]
print('PASS parity tangents, three exclusions and six forced profiles')
G=[
(18,51,4,31,3,9,284,3150),(18,52,4,32,3,9,272,3314),
(19,54,4,31,4,8,280,3251),(19,55,4,32,4,8,264,3423),
(20,58,4,33,3,7,280,3524),(18,51,1,9,1,7,252,3150),
(18,51,2,16,3,7,252,3150),(19,55,2,18,2,6,272,3423),
(20,58,3,25,3,7,272,3524)]
for r,s,k,q,a,d,low,z in G:
    assert group(r,s,k,q,a,d)==low and W(r,s)==z
    strict(r,s,low)
def A(r,s,h):return 2*T(r,s)+16*(2*r-2*h)-296+8*(r%2==0)
for r,s in pairs:
    if r>=16:strict(r,s,A(r,s,r-16))
assert [13*A(r,r+F(r),r-16)-W(r,r+F(r)) for r in range(16,21)]==[400,399,430,261,92]
for r,s,low in [(15,41,228),(16,44,272),(16,45,268),(17,48,264)]:
    assert A(r,s,max(1,r-15))==low
    strict(r,s,low)
out=[(r,s,4,s-r-(r-16)-int(r>18)) for r,s in pairs if r>=18 and s-r<=32+2*(r-16)-2]
assert out==[z[:4] for z in G[:5]]
print('PASS nine grouped bounds and all four-face exclusions')

# Confirm all triangle caps needed. For at most seven edges on arbitrarily
# many vertices, use the induction by deleting minimum positive degree d.
caps=[0]
for e in range(1,8):
    dims=[d for d in range(1,e+1) if any(d<n and n*d<=2*e<=n*(n-1) for n in range(2,2*e+1))]
    caps.append(max(caps[e-d]+comb(d,2) for d in dims))
assert caps==[0,0,0,1,1,2,4,4]
edges=list(combinations(range(5),2))
faces=list(combinations(range(5),3))
graphs={}
for mask in range(1024):
    E={a for i,a in enumerate(edges) if mask>>i&1}
    tris=[f for f in faces if set(combinations(f,2))<=E]
    graphs[mask]=(E,tris)
C=[max(len(t) for E,t in graphs.values() if len(E)==j) for j in range(11)]
assert C==caps+[5,7,10]
mintr=[min(s-r-2*(r-1)+6 for R,s in pairs if r==R) for r in range(5,21)]
maxed=[r-1-6-x for r,x in enumerate(mintr,5)]
assert mintr==[2,2,2,2,3,2,3,3,3,4,4,4,5,5,5,6]
assert maxed==[-4,-3,-2,-1,-1,1,1,2,3,3,4,5,5,6,7,7]
assert all(e<0 or caps[e]<t for e,t in zip(maxed,mintr))
print("PASS all m>=6 excluded when there is no four-face")

def options(r,s,m):
    for e in range(comb(m,2)+1):
        t=r-1-m-e
        if 0<=t<=C[e] and m+2*e+3*t>=s-r:yield e,t
m4=[(r,s) for r,s in pairs if list(options(r,s,4))]
m5=[(r,s,e,t) for r,s in pairs for e,t in options(r,s,5)]
assert m4==[(5,9),(6,12),(7,15),(8,18),(9,22),(10,24),(10,25),
            (11,28),(12,31),(12,32),(13,34),(13,35),(14,38),(14,39),
            (15,41),(15,42),(15,43)]
assert m5==[(10,24,3,1),(13,34,5,2),(15,41,6,3),(16,44,6,4),(16,44,7,3),
            (16,45,6,4),(17,48,7,4),(18,51,8,4),(19,54,8,5),(19,54,9,4),
            (19,55,8,5),(20,58,9,5)]
gaps=[]
for r,s in set(m4)|{(r,s) for r,s,e,t in m5}:
    if r<8:continue
    z=24*r+2*T(r,s)-140
    strict(r,s,z)
    gaps.append((13*z-W(r,s),r,s))
assert min(gaps)==(4,8,18)
assert sum(forced[7,15][i] for i in [0,3,5,7])<8
assert sum(forced[19,54][i] for i in [0,3,5,6,7])<35
assert sum(forced[16,44][i] for i in [0,3,5,6,7])==28
assert 8*T(20,58)+8*24-3*64-5*16==272
strict(20,58,272)
print('PASS no four-face table, slope prefix bound, minimum margin 4/13')

# Check all choices of t triangular faces in the five-vertex argument.
tests=0
for r,s,e,t in m5:
    assert 5+2*e+3*t==s-r+int((r,s,e,t) in [(16,44,6,4),(19,54,8,5)])
    for E,tris in graphs.values():
        if len(E)!=e:continue
        for selected in combinations(tris,t):
            tests+=1
            freq=sorted(1+sum(i in f for f in E)+sum(i in f for f in selected)
                        for i in range(5))
            if r in [10,13]:assert freq[-1]>max(forced[r,s])
            elif (r,s,e,t)==(16,44,7,3):assert freq[0]<5
            elif r in (15,16,17):assert freq[0]<=max(1,r-15)
            elif r==18:assert freq[-1]>=9 or freq[-2]>=8
            elif r==19 and s==55:assert freq[-2]>=9
            else:assert (r,s) in [(19,54),(20,58)]
print('PASS all 1024 graphs,',tests,'five-vertex choices including subsets of available triangles')

# Small endpoints and two independent error controls.
assert 2*6-8+4==8<9
assert all(2**d+(7-d)*2**(d-1)>42 for d in range(5,8))
assert 16+12+8+8==44>42
assert all(any(set(x)&set(y) for x,y in combinations(E,2))
           for E in combinations(list(combinations(range(4),2)),3))
assert 16+8*3<=42
print('REJECT relying on three arbitrary 8-chamber increments in rank four')
assert group(19,55,4,32,3,8)==264
assert 13*(group(19,55,4,32,3,8)-4)<=3423
print('REJECT omitting parity at (19,55), top four sum 32, tangent bounds 260 vs 264')
print('PASS arithmetic of the alternative proof. The general deductions are ordinary mathematics.')
