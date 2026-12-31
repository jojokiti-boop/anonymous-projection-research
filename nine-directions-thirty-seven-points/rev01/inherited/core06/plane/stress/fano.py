"""Self-contained finite part of S9, including direct dot products. Python 3.10+."""
from collections import Counter
from itertools import combinations,permutations
from math import prod
from pathlib import Path
import json,sys
def need(x,msg):
    if not x:raise ValueError(msg)
def relabel(F,p):
    return tuple(sorted(tuple(sorted(p[i]for i in a)) for a in F))
def switch(G,i):
    p=list(range(7))
    for a in G:
        if i in a:
            x,y=[j for j in a if i!=j]
            p[x],p[y]=y,x
    need(len(set(p))==7 and sum(x!=y for x,y in enumerate(p))==6,'three swaps')
    return relabel(G,p)
def site(G,z):
    return (sum(prod(z[i]for i in range(7)if i not in a)for a in G),
            sum(prod(z[i]for i in a)for a in G))
def histogram(X,t):
    return Counter(x+t*y for x,y in X)
def moment(D):
    return sum(s*site(G,range(7))[1]**7 for G,s in D.items())
def run():
    I=range(7)
    F=tuple(a for a in combinations(I,3) if (a[0]+1)^(a[1]+1)^(a[2]+1)==0)
    D={}
    for p in permutations(I):
        G=relabel(F,p)
        s=(-1)**sum(i>j for i,j in combinations(p,2))
        need(D.setdefault(G,s)==s,'parity')
    need(list(sorted(Counter(D.values()).items()))==[(-1,15),(1,15)],'orbit')
    for G in D:
        for i in I:
            H=switch(G,i)
            need(D[H]==-D[G] and switch(H,i)==G,'matching')
            # Polynomial equality of the fourfold products, represented
            # by a multiset of sorted variable indices with repetitions.
            def projection(P):
                return (Counter(tuple(j for j in I if j not in a)for a in P)+
                        Counter(tuple(sorted((i,)+a)) for a in P))
            need(projection(G)==projection(H),'coefficient test')
    v=prod(j-i for i,j in combinations(I,2))
    M=moment(D)
    need(M==-105*v!=0,'moment')
    bad=D.copy()
    G=next(P for P in D if site(P,I)[1]!=0)
    bad[G]*=-1
    need(moment(bad)!=M,'changed sign')
    print('Labelled planes',len(D),'switch coefficient tests',len(D)*7)
    print('M(0,...,6)',M,'Vandermonde',v,'factor',M//v,'changed sign rejected')
    z=[-7,-4,-3,0,2,5,13,16]
    U,V=([site(G,z) for G in D if D[G]==s]for s in (1,-1))
    h=1+max(y for x,y in U+V)-min(y for x,y in U+V)
    def shift(W):return [(x-z[7]*h,y+h) for x,y in W]
    X=U+shift(V);Y=V+shift(U)
    need(Counter(X)!=Counter(Y) and len(X)==len(Y)==30,'unequal multisets')
    need(all(histogram(X,t)==histogram(Y,t) for t in z),'dot products')
    need(histogram(X,19)!=histogram(Y,19),'extra row')
    print('Two size-30 multisets, eight matching histograms, extra row unequal')
    return dict(planes=[(G,D[G])for G in sorted(D)],moment=M,z=z,X=X,Y=Y,extra=19)
raw=json.dumps(run(),separators=(',',':'),sort_keys=True)+'\n'
path=Path(__file__).with_name('fano.json')
if '--generate' in sys.argv:path.write_text(raw)
need(path.read_text()==raw,'certificate mismatch')
print('PASS')
