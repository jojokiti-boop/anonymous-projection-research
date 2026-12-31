"""Arithmetic safeguards for Section 9. Never expands the largest direction.
Only the four-row example at b<=3 is enumerated. The general proof is analytic.
"""
from collections import Counter
from itertools import permutations,product
from pathlib import Path
from math import gcd
import json,sys
if not __debug__:raise RuntimeError("assertions required")
base=1<<73
radix=37
e=[73*radix**j for j in range(6)]
assert e==[73,2701,99937,3697669,136813753,5062108861]
assert 2*37-2==72 and (1<<72)<base
assert 36*sum(37**j for j in range(6))==37**6-1
out={"convention":"Each [a,k] in power_rows denotes the exact row (a, 2^k).",
     "literal_rows":[[1,0],[0,1],[1,1]],"power_rows":[[1,j] for j in e],
     "max_size":37,"height_bound":1<<72,"substitution_base":base,"radix":radix}
path=Path(__file__).resolve().parents[1]/'certificates'/'integer.json'
blob=json.dumps(out,indent=2)+'\n'
if '--write' in sys.argv:path.write_text(blob)
assert path.read_text()==blob
print('Literal rows',out['literal_rows'],'power exponents',e)
print('Largest coordinate bit length',e[-1]+1)
# Digit inversion at endpoints and in each single digit.
def weight(j):return sum(d*37**i for i,d in enumerate(j))
for ds in list(product((0,1,35,36),repeat=6))+[tuple(d if t==i else 0 for t in range(6)) for i in range(6) for d in range(37)]:
    x=weight(ds)
    assert tuple(x//37**i%37 for i in range(6))==ds
def substitute(terms,r,B):
    # Two-variable examples only.
    return sum(c*B**(i+r*j) for (i,j),c in terms.items())
alias={(36,0):1,(0,1):-1}
oversized={(1,0):1,(0,0):-base}
assert substitute(alias,36,base)==0 and substitute(alias,37,base)!=0
assert substitute(oversized,37,base)==0 and substitute(oversized,37,base+1)!=0
print('Boundary examples: radix 36 identifies u0^36 with u1. A coefficient as large as B permits u0-B.')
# Integer row echelon by gcd-normalized combinations.
def rank(rows):
    piv={}
    for w in rows:
        for i in sorted(piv):
            if w[i]:
                v=piv[i]
                w=[x*v[i]-y*w[i] for x,y in zip(w,v)]
                h=gcd(*w)
                if h:w=[a//h for a in w]
        if any(w):piv[next(i for i,x in enumerate(w) if x)]=w
    return len(piv)
def delta(i,j,b):return [int(t==i)-int(t==j) for t in range(b)]
def sample(b):
    L=list(permutations(range(b)))
    counts=Counter()
    for s2,s3,s4 in product(L,repeat=3):
        # Negative x-coordinates fixed by identity, y by inverse of second.
        inv=[s2.index(i) for i in range(b)]
        def h(t):
            return [delta(j,s[j],b)+[a*d for d in delta(j,inv[s[j]],b)]
                    for s,a in ((s3,1),(s4,t)) for j in range(b)]
        # Every minor in the single variable has degree <= b-1.
        # b distinct evaluations therefore recover the generic rank by taking a maximum.
        ref=max(rank(h(t)) for t in range(b))
        trial=h(base)
        assert rank(trial)==ref
        forced=[]
        for j,k in product(range(b),repeat=2):
            pair=[delta(j,k,b)+[0]*b,[0]*b+delta(j,inv[k],b)]
            generic=max(rank(h(t)+pair) for t in range(b))
            assert rank(trial+pair)==generic
            if generic==ref:forced.append((j,k))
        assert forced
        counts[ref]+=1
    print('Four rows, first matching identity, b',b,'patterns',sum(counts.values()),
          'ranks',dict(sorted(counts.items())))
    return sum(counts.values())
assert sum(sample(b) for b in (1,2,3))==225
# A three-observation ambiguity remains if the fourth duplicates the third.
# Use cyclic permutations with no common edge.
def cyclic(t):
    return [delta(j,(j+2)%3,3)+[a*d for d in delta(j,(j+1)%3,3)]
            for a in (1,t) for j in range(3)]
assert rank(cyclic(1))<rank(cyclic(base))
print('Repeated fourth row decreases cyclic rank',rank(cyclic(base)),'to',rank(cyclic(1)))
print('PASS small consistency and negative controls only. No enumeration at 37.')
