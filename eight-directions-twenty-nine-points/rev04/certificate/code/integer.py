"""Integer list by bounded equal-length sums, including an independent short cancellation test."""
from itertools import combinations_with_replacement as cwr
from math import comb
from hashlib import sha256
from pathlib import Path
import sys,json
if not __debug__:raise RuntimeError("require assertions")
d=lambda i:comb(i,i//2)
base=2**51
m=28
assert all(d(i)**m<=d(m)**i for i in range(m+1))
assert base//2<=d(m)**2<base
w=(0,1,67,642,12284,178133)
s={sum(v) for v in cwr(w,m)}
assert len(s)==comb(m+5,5)==237336
# A second direct check prunes signed high digits by a necessary interval.
count=0
def rec(i,remain,P,N):
 global count
 if i==0:
  count+=1
  assert remain==P==N==0
  return
 for a in range(N-m,m-P+1):
  p=P+max(0,a); n=N+max(0,-a)
  r=remain-w[i]*a
  if -(m-n)*w[i-1]<=r<=(m-p)*w[i-1]:rec(i-1,r,p,n)
rec(5,0,0,0)
assert count==1
# One earlier value violates the sum criterion. This alone says nothing about separation.
bad=(0,1,28,642,12284,178133)
assert 28*bad[1]==bad[2]+27*bad[0]
assert d(m)**2-base!=0 and base-base==0
for n in (28,29,30):
 for k in range(1,17,2):
  assert {(k-x)%(2*n) for x in range(0,2*n,2)}==set(range(1,2*n,2))
certificate=dict(terms=len(s),coefficient=d(m)**2,base=base,weights=w,
  radix29=[51*29**i for i in range(5)],signed_exponents=[51*(v-89066) for v in w],
  sums_sha256=sha256(b''.join(a.to_bytes(4,'big') for a in sorted(s))).hexdigest(),
  only_zero_relation=count,negative_weights=bad,collision='28*1=28+27*0')
print(certificate)
p=Path(__file__).resolve().parents[1]/'data/weights.json'
z=json.dumps(certificate,sort_keys=True,indent=2)+'\n'
if sys.argv[1:]==['--emit']:p.write_text(z)
assert z==p.read_text()
print("PASS powers, coefficient and collision controls")
