# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Kotaro Tanzawa
if not __debug__:
    raise SystemExit("run without -O")
from math import isqrt
from functools import cache
F=lambda n:sum(j.bit_count() for j in range(n))
assert all(2*F(u)<=5*u for u in range(1,37))
assert [F(u) for u in range(33,37)]==[81,83,85,88]
@cache
def D(a,t):
    if t==0:return 0
    return max(F(b)+D(a,t-b) for b in range(1,min(a,t)+1))
kept={}
for R in range(5,18):
    lo=(8*R-isqrt(80*R)+1)//2
    hi=R+F(R)
    assert 8*R-2*lo<=0 or (8*R-2*lo)**2<=80*R
    assert 8*R-2*(lo-1)>0 and (8*R-2*(lo-1))**2>80*R
    if lo<=hi:
        E=[e for e in range(1,R) if e+F(R-e)+D(R-e,e)>=lo-R]
        kept[R]=(lo,hi,E,F(R)-(lo-R))
assert kept=={5:(10,10,[1,2,3],0),8:(20,20,[4],0),15:(43,43,[7],0),16:(47,48,[8],1),17:(50,50,[1,8,9],0)}
assert 3*9+5<33
assert all(32+a+3*(9-a)>=51 for a in range(1,5))
assert 32+4*5>50

print("all checks passed")
