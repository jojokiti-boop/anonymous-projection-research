"""Independent arithmetic audit of a fixed input. Python 3.10+, standard library."""
from pathlib import Path
from io import BytesIO, StringIO
from hashlib import sha256
from binascii import crc32
from zipfile import ZipFile
from itertools import combinations as choose, combinations_with_replacement as reps, product
from collections import Counter
import csv
if not __debug__:raise SystemExit("Use assertions")
data=Path(__file__).resolve().parents[1]/"data"
eq=[int(a["line"]) for a in csv.DictReader((data/'H175.csv').open()) if a["route"]=="E"]
def box(m):
    return {tuple(m[j] for j in J) for k in range(len(m)+1) for J in choose(range(len(m)),k)}
sing={(i,) for i in range(6)}
def support(m):return len(set(m)&set(range(6)))
def boxes(n):return {m:box(m)|sing for m in reps(range(8),n) if support(m)>=3}
from fractions import Fraction as Fr
def determinant(A):
    M=[list(map(Fr,row)) for row in A]
    n=len(A); d=Fr(1)
    for j in range(n):
        p=next((i for i in range(j,n) if M[i][j]),None)
        if p is None:return 0
        if p!=j:
            M[p],M[j]=M[j],M[p];d=-d
        x=M[j][j];d*=x
        for i in range(j+1,n):
            f=M[i][j]/x
            for k in range(j,n):M[i][k]-=f*M[j][k]
    assert d.denominator==1
    return int(d)

def mul(poly,factor):
    ans=Counter()
    for a,x in poly.items():
        for b,y in factor.items():ans[tuple(i+j for i,j in zip(a,b))]+=x*y
    return ans
def cubic(d):
    H={e:1 for e in product([0,1],repeat=3) if sum(e)==d}
    for i in [0,0,1,1]:
        f=[0,0,0];f[i]=1
        H=mul(H,{tuple(f):1,(0,0,1):-1})
    return [[H[i,j,k] for k in range(6)] for i,j in reps(range(4),2)]


mat=[cubic(i) for i in range(4)]
for r in csv.DictReader((data/'minors.csv').open()):
    s=r['case']
    if s.startswith("one"): M=mat[int(s[-1])]
    elif s.startswith("two"): M=[x+y for x,y in zip(mat[int(s[-2])],mat[int(s[-1])])]
    else:
        assert s=='three_roots'
        M=[[a-b for a,b in zip(x,y)] for x,y in zip(mat[3],mat[0])]
    ii,jj=([int(i) for i in r[k].split()] for k in ('rows_zero_based','columns_zero_based'))
    assert len(ii)==len(jj)==int(r['size'])
    d=determinant([[M[i][j] for j in jj] for i in ii])
    assert d and d==int(r['determinant'])
    print(s,len(ii),d)
controls=[]
def control(code, claim, value, why):
    controls.append([code,claim,value,why])
assert 6+6+2==14 and 1+1+2==4 and 12+12+5==29
control('O','Regular dimensions alone contradict the totals','6 6 2 | 12 12 5','Exceptional d=2 m=2 must be ruled out')
assert len(box((0,1,2,3))|sing)==18
control('J1','The fourth box cutoff holds also at 18','16+2=18','Restrict to R at most 17 for J1')
# A rank-one moving test with a supporting array of degree two
array=lambda t: (t,t*t)
assert array(0)==(0,0) and determinant([array(1),array(2)])!=0
control('D2','A moving row never has a base zero','(t,t^2) vanishes at 0','No-common-zero argument uses degree one')
# One symmetric polynomial with nonzero moving-base fifth coefficient.
def poly(a,x):return sum(c*x**i for i,c in enumerate(a))
from math import comb
f=[(2 if j==0 else 1)*comb(5,j) for j in range(6)]
assert f[0] and f[5]==1 and all(poly(f,e)==1+(1+e)**5 for e in range(7))
control('J3','Exchange alone removes the fifth term','z^5+(z+e)^5 has coefficient 1','Lower orders must vanish as identities')
# Symmetric square of two variables with the doubled determinant pairing.
def mix(v,w):return [2*v[0]*w[0],v[0]*w[1]+v[1]*w[0],2*v[1]*w[1]]
def form(v,w):return v[0]*w[2]+v[2]*w[0]-2*v[1]*w[1]
p,q=(1,0),(0,1)
diag=[mix(a,a) for a in (p,q,(1,1))]
assert determinant(diag)!=0 and form(diag[0],diag[1])==4
assert all(form(mix(v,v),mix(v,v))==0 for v in [(1,x) for x in range(5)])
control('J4','A third diagonal direction is harmless','binary symmetric square and determinant','The diagonal spans 3 and the pairing is nonzero')
# A symmetric form with k=6 and kprime=7 and a separate 26-rank bound.
m=[[int((i==j and i<6) or (i+j==13 and min(i,j)==6)) for i in range(8)] for j in range(8)]
assert determinant(m)==-1 and all(m[6][j]==0 for j in range(7))
assert 2+2*5+2*7==56-2*15==26
control('P','Equal row ranks follow from symmetry','I6 plus hyperbolic plane','Extension in (H-c) requires equal ranks')
# Diagonal of a quartic-curve quadric may have exactly eight prescribed roots.
a=[1]
for i in range(8):
    b=[0]*(len(a)+1)
    for j,x in enumerate(a):b[j]-=i*x;b[j+1]+=x
    a=b
assert all(poly(a,x)==0 for x in range(8)) and poly(a,8)==40320
# Each coefficient is realized by X_min(j,4) X_(j-min(j,4)).
assert all(0<=j-min(j,4)<=4 for j in range(9))
control('X','Eight quartic points force the ninth',' '.join(map(str,a)),'Ascending coefficients give 40320 at 8. Only six diagonal tests in the marked case')
# C=(z^2,-2z,1), beta=(1,z,z^2). Verify formal products through degree 4.
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
for z in range(5):
    C=(z*z,-2*z,1);Cp=(2*z,-2,0)
    beta=(1,z,z*z);bp=(0,1,2*z);bpp=(0,0,2)
    assert dot(C,beta)==dot(C,bp)==0
    assert dot(Cp,bp)==-2 and dot(C,bpp)==2
control('P5','C commutes with slope differentiation','C beta_prime=0 but C beta_second=2','Differentiate the relation before applying C')
control('F4','Equality gives an immediate contradiction',' '.join(map(str,eq)),'These four need the five-space load argument')

# Section 13. The two coordinates are quadratic relations on the quintic.
# Eleven samples certify both polynomials of degree at most ten.
def square(x):
    return x[0]*x[2]-x[1]**2, x[0]*x[3]-x[1]*x[2]
assert all(square([t**j for j in range(6)])==(0,0) for t in range(11))
assert square([1,0,1,0,0,0])==(1,0) and square([1,0,0,1,0,0])==(0,1)
control('Density','All squares span at most one dimension','quintic diagonal zero | e0+e2 and e0+e3 give rank two','Only the curve squares are restricted')
assert controls==list(csv.reader((data/"negative.csv").open()))[1:]
print('PASS 10 local controls. H equalities in focus29 CSV lines',eq)
