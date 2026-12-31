#!/usr/bin/env python3
"""Full finite records for Sections 10 and 11. Only integers and rational numbers."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from io import StringIO
from csv import writer
from sys import argv
if not __debug__:raise RuntimeError('omit -O')
def emit(name,header,data):
    f=StringIO()
    w=writer(f,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(data)
    file=Path(__file__).resolve().parents[1]/'data'/(name+'.csv')
    b=f.getvalue().encode('ascii')
    if argv[1:]==['--emit']:file.write_bytes(b)
    assert file.read_bytes()==b
    print('PASS',file.name,len(data),'data rows')

def cycledata():
    # Generate derangement types by adjoining largest parts.
    a=[set() for _ in range(21)]
    a[0].add(())
    for i in range(2,21):
        for s in range(i,21):
            a[s].update(t+(i,) for t in a[s-i])
    beta=Q(1,5)
    rec=[]
    for t in sorted(a[20],key=lambda t:(len(t),t)):
        k=len(t)
        maxima=[max(j-beta*j*(j-1) for j in range(s+1)) for s in t]
        assert all(v==(8 if s==2 else 9)*beta for v,s in zip(maxima,t))
        val=(20-k)*(1/(4*beta)+8*beta)+sum(maxima)
        bound=Q(61*20-33*k,20)
        assert val<=bound and t.count(2)>=3*k-20
        if k>=7: assert bound<50
        if k>=8: assert bound<48
        rec.append([' '.join(map(str,t)),k,t.count(2),20-k,val,bound,int(val<50),int(val<48)])
    assert len(rec)==137
    for lim,goal,target in [(7,Q(989,20),50),(8,Q(239,5),48)]:
        data=[row for row in rec if row[1]>=lim]
        assert max(row[4] for row in data)==goal
        print('PASS k >=',lim,'types',len(data),'max bound',goal,'below',target,'margin',target-goal)
    # At beta=1/4 the k=8 bound alone is tight at 48.
    b=Q(1,4)
    assert (1/(4*b)+8*b)*12+8*max(j-b*j*(j-1) for j in range(4))==48
    print('REJECT beta=1/4 as a strict certificate for k=8.')
    emit('cycles','lengths cycles twos rank exact_beta_bound uniform_bound below50 below48',rec)

def strips():
    rec=[]
    for a,b in product(range(7),repeat=2):
        x,y=[(6+j,12-2*j,j) for j in (a,b)]
        A,B=[sum(v*Q((4-7*i)**2,512) for i,v in enumerate(z)) for z in (x,y)]
        val=A+B+Q(9,64)
        assert val>Q(5,8)
        rec.append([*x,*y,A,B,val,val-Q(5,8)])
    emit('strips','a0 a1 a2 b0 b1 b2 flank_a flank_b local_lower gap',rec)

def graphs():
    rec=[]
    edges=list(combinations(range(5),2))
    print('Graph mask low to high:',*edges)
    for mask in range(1024):
        adj=[0]*5
        for i,(u,v) in enumerate(edges):
            if mask&(1<<i):
                adj[u]|=1<<v
                adj[v]|=1<<u
        deg=[m.bit_count() for m in adj]
        incidence=[sum((adj[v]&adj[w]).bit_count() for w in range(5) if adj[v]&(1<<w))//2 for v in range(5)]
        p=sum(deg)//2
        q=sum(incidence)//3
        use=int(p<=8 and q>=13-p)
        f=[1+x+y for x,y in zip(deg,incidence)]
        if use:assert q==5 and f.count(9)==2
        rec.append([mask,p,q,*f,use])
    assert sum(row[-1] for row in rec)==30
    emit('graphs','mask edges triangles f0 f1 f2 f3 f4 candidate',rec)

if __name__=='__main__':
    cycledata()
    strips()
    graphs()

