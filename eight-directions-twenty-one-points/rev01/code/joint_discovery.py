"""Optional deterministic search for the eight permutations in joint.py, using CPython 3.12. The certificate itself is literal in joint.py."""
import random
r=random.Random(21)
V=list(range(21))
def split(L):
 return [L[:2],L[2:4],L[4:7],L[7:10],L[10:13],L[13:17],L[17:]]
def shift(cols):
 v=list(range(21))
 for c in split(cols):
  for a,b in zip(c,c[1:]+c[:1]): v[a]=b
 return v
perms=[V,shift(V)]
def disj(p):
 return all(v not in [w[i] for w in perms] for i,v in enumerate(p))
while True:
 cols=[0,6,2,7]+r.sample([x for x in V if x not in [0,6,2,7]],17)
 rows=[8,9,10,11]+r.sample([x for x in V if x not in [8,9,10,11]],17)
 c=shift(cols)
 pp=[cols[rows.index(x)] for x in V]
 qq=[c[x] for x in pp]
 if disj(pp) and disj(qq) and sum(a>b for i,a in enumerate(pp) for b in pp[i+1:])%2==0:perms.extend([pp,qq]);break
while len(perms)<8:
 pp=r.sample(V,21)
 if disj(pp): perms.append(pp)
print('P = [')
for p in perms:print('   ',p,',')
print(']')
