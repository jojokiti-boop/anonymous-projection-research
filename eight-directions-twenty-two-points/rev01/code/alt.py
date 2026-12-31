#!/usr/bin/env python3
"""Integer checks and graph controls for the omission proof in alt.md."""
from itertools import combinations
from math import comb,isqrt

if not __debug__: raise RuntimeError('run without -O')
def F(n):return sum(x.bit_count() for x in range(n))
def L(r):return 4*r-isqrt(28*r)
def T(r,s):return 8*r-2*s
def W14(r,s):return 308*r-T(r,s)**2
def H(r,k,t):
    a=t//k
    a-=(r-a)%2
    j=(t-k*a)//2
    assert k*a+2*j==t and 0<=j<=k
    return (k-j)*max(0,a)**2 + j*max(0,a+2)**2
def combine(r,s,k,t):
    return H(r,k,t)+H(r,8-k,T(r,s)-t)
pairs=[(r,s) for r in range(5,22) for s in range(L(r),r+F(r)+1)]
assert len(pairs)==55 and min(T(*x) for x in pairs)>0
fails={(r,s):(H(r,8,T(r,s)),W14(r,s)) for r,s in pairs if 14*H(r,8,T(r,s))>W14(r,s)}
assert fails=={(7,14):(104,1372),(13,33):(184,2560),(16,43):(228,3164),(19,53):(272,3736)}
print("PASS 55 scalar pairs, uniform Gram exclusions",fails)
# At most four active slopes. Check by enumerating only the small ranks.
def profiles(total,k,lo,hi):
    if k==0:
        if total==0:yield ()
        return
    for x in range(max(lo,total-hi*(k-1)),min(hi,total//k)+1):
        for y in profiles(total-x,k-1,x,hi):yield (x,)+y
small=[]
for r,s in pairs:
    if r>=9: assert 2*L(r)>5*r-4
    if r>=9:continue
    for p in profiles(s,8,1,r-1):
        if p[1]+p[2]+p[6]+p[7]>r:continue
        if 14*sum(max(0,r-2*j)**2 for j in p)>W14(r,s):continue
        small.append((r,s,p))
assert small==[(5,9,(1,)*7+(2,)),(6,12,(1,)*4+(2,)*4),(6,13,(1,)*3+(2,)*5)]
print("PASS at most four slopes, raw survivors",[(r,s) for r,s,p in small])
assert 16+12+12+8==48>44==16+12+8+8
print("REJECT using the old 44-chamber comparison alone.")
# At most five active slopes.
continuous=[]
for r,s,lower in [(16,45,260),(17,47,264),(18,50,296),(19,53,344),(20,57,452),(21,60,504)]:
    t=4*s-10*r
    assert 4*t>T(r,s) and combine(r,s,2,t)==lower and 14*lower>W14(r,s)
    for j in range(s,r+F(r)+1):
        v=4*j-10*r
        a=T(r,j)
        gap=21*v*v+7*(a-v)**2-3*W14(r,j)
        assert a>=v and 42*v>16*a and gap>0
        if j==s:continuous.append(gap)
print("PASS five-slope continuous 42-fold gaps",*continuous)
assert [F(j+1) for j in range(6)]==[0,1,2,4,5,7]
assert all(F(i+1)+F(j+1)<=F(i+j+1) for i in range(6) for j in range(6-i))
assert [2*(L(r)-r+10)//3+F(r-15) for r in range(16,21)]==[24,27,30,33,36]
face=[(r,s) for r,s in pairs if r>=16 and 2*(s-r+10)//3+F(r-15)>=s-r]
assert face==[(21,60),(21,61),(21,62)]
for (r,s),a,b in zip(face,[12,10,10],[312,344,328]):
    q=s-r-7
    assert s-q-2*((q+3)//4)==a
    t=2*r-2*a
    assert 4*t>T(r,s) and combine(r,s,2,t)==b and 14*b>W14(r,s)
print("PASS four-face crude survivors and refined exclusions",face)
tri=(0,0,0,1,1,2,4,4,5,7)
for r,s in pairs:
    for m in range(7,r):
        e=4*r-s-3-2*m
        t=s-3*r+2+m
        assert (e<=4 and t>=2 if r<=16 else e<=7 and t>=5)
        assert e<0 or t>tri[e]
tests={
(5,10,24):([(3,1)],6,4,152,2056),
(5,11,27):([(4,1)],4,4,168,2232),
(5,12,30):([(5,1)],6,5,192,2400),
(5,13,34):([(5,2)],6,6,224,2708),
(5,14,37):([(6,2)],6,6,220,2868),
(5,15,40):([(6,3),(7,2)],6,6,224,3020),
(5,15,41):([(6,3)],6,7,248,3176),
(5,16,44):([(6,4),(7,3)],6,7,248,3328),
(6,17,47):([(6,4)],3,7,344,3472),
(6,18,50):([(7,4)],3,7,296,3608),
(6,20,57):([(8,5)],6,9,332,4044),
(6,21,60):([(9,5)],6,9,336,4164),
}
found={}
for m in (5,6):
    for r,s in pairs:
        if (r,s) in fails or (m==5 and (r>16 or (r==16 and s>=45))):continue
        upper=min(comb(m,2),4*r-s-3-2*m)
        assert upper<=9 and (m>5 or upper<=7)
        for e in range(upper+1):
            t=r-1-m-e
            if 0<=t<=tri[e]:found.setdefault((m,r,s),[]).append((e,t))
assert found=={x:t[0] for x,t in tests.items()}
for (m,r,s),(et,j,a,lb,w14) in tests.items():
    k=9-j
    t=k*(r-2*a)
    assert 8*t<=k*T(r,s) and combine(r,s,k,t)==lb and 14*lb>w14==W14(r,s)
    for e,t in et:
        assert m+2*e+3*t-s+r==int((r,s,e) in ((15,40,6),(16,44,6)))
print("PASS twelve graph rows and fourteen face counts.")
# Check the graph implications directly on labelled graphs. This is not used
# to prove the small triangle bound on arbitrarily many nonisolated vertices.
ng=nf=0
for m in (5,6):
    V=range(m)
    edges=list(combinations(V,2))
    triangles=[(t,set(combinations(t,2))) for t in combinations(V,3)]
    for e in range(10):
        relevant=[(r,s,t,j,a) for (mm,r,s),(et,j,a,lb,w) in tests.items() if mm==m for ee,t in et if ee==e]
        for es in combinations(edges,e):
            E=set(es)
            ts=[t for t,u in triangles if u<=E]
            ng+=1
            assert len(ts)<=tri[e]
            for r,s,t,j,a in relevant:
                for chosen in combinations(ts,t):
                    nf+=1
                    v=sorted(1+sum(i in edge for edge in es)+sum(i in f for f in chosen) for i in V)
                    # If p_j <= a-1 among six, at most 6-j active ranks can exceed a-1.
                    excess=sum(max(0,w-(a-1)) for w in v[:m-(6-j)])
                    assert excess>sum(v)-(s-r)
print("PASS labelled graphs with at most nine edges",ng,"row-specific triangle choices",nf)

