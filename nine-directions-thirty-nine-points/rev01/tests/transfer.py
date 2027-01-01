"""A degree-sharp 39-label minor. Integer elimination and exact digit tests."""
from math import comb
from collections import Counter
from pathlib import Path
import json
def check(x,why):
    if not x:raise ValueError(why)
def minor(u,v):
    # sigma1=sigma2=id, next three the same full cycle. Delete site 38 in x and y.
    # Order by j and coordinate. Each diagonal 2-by-2 block has determinant u-t_j.
    A=[]
    for j in range(38):
        for t in [v if j==37 else 1,u]:
            r=[0]*78
            r[2*j:2*j+4]=[1,t,-1,-t]
            A.append(r[:76])
    prev=1
    for k in range(75):
        pivot=A[k][k]
        if not pivot:return 0 # block triangular here with the tested nonzero pivots
        for i in range(k+1,76):
            for j in range(k+1,76):
                x,rem=divmod(pivot*A[i][j]-A[i][k]*A[k][j],prev)
                check(not rem,'Bareiss remainder')
                A[i][j]=x
        prev=pivot
    return A[-1][-1]
def evaluate(poly,u,v):return sum(c*u**i*v**j for (i,j),c in poly.items())
def main():
    # Coefficients in the claimed (u-1)^37 (u-v) minor.
    poly={}
    for k in range(38):
        c=comb(37,k)*(-1)**(37-k)
        poly[k+1,0]=c
        poly[k,1]=-c
    check(poly[38,0]==poly[0,1]==1,'boundary monomials')
    for u,v in [(2,5),(-3,9),(4,-4),(2**77,(2**77)**39)]:
        check(minor(u,v)==evaluate(poly,u,v)==(u-1)**37*(u-v)!=0,'minor')
    for radix,count in [(38,75),(39,76)]:
        power=Counter(i+radix*j for i,j in poly)
        check(len(power)==count and (radix==39 or power[38]==2),'digit multiplicity')
    digits=[77*39**i for i in range(6)]
    ref=json.loads((Path(__file__).resolve().parents[1]/'data/integer39.json').read_text())
    check(ref==dict(literal=[[1,0],[0,1],[1,1]],power2=[[1,e] for e in digits],radix=39,
                    order_bound=76,degree_per_variable=38,coefficient_bound=2**76,base=2**77),'integer certificate')
    print('PASS 76x76 pattern minor, 76 monomials; radix 38 retains 75 powers, radix 39 all 76')
    print('integer rows after the first three as (1,2^exponent)',digits)
if __name__=='__main__':main()
