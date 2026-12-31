"""Exact finite comparison with LS v4 Eq. (1c) at the two endpoints; not a minimum theorem."""
from fractions import Fraction as F

S = 10**30

def down(x): return (x.numerator * S)//x.denominator
def up(x): return -((-x.numerator * S)//x.denominator)
def log_small(x):
    # x in [1,2], atanh series with a rational tail bound.
    y = (x-1)/(x+1)
    q = sum((2*y**(2*i+1)/F(2*i+1) for i in range(48)), F(0))
    tail = 2*y**97/(F(97)*(1-y*y))
    return q, q+tail

def log_bounds(x):
    b=x.bit_length()-1
    l,h=log_small(F(x,2**b)); a,z=log_small(F(2))
    return l+b*a,h+b*z,a,z

def check(n):
    l,h,a,z=log_bounds(2*n)
    min_margin=None
    for m in range(2,429):
        low=[down(l/z)]; high=[up(h/a)]
        for j in range((m+1)//2):
            x=1-F(m,4*(m-j))/l
            y=1-F(m,4*(m-j))/h
            assert 0<x<=y<1
            low.append(low[-1]*down(x)//S)
            high.append((high[-1]*up(y)+S-1)//S)
        wins=[]
        for q in range(2,m+1):
            t,r=divmod(m,q)
            L=(q-r)*low[t]+(r*low[t+1] if r else 0)
            H=(q-r)*high[t]+(r*high[t+1] if r else 0)
            if m<428:
                assert L>=(q-1)*S,(n,m,q,L)
                d=L-(q-1)*S
                min_margin=d if min_margin is None else min(min_margin,d)
            elif H<(q-1)*S:wins.append(q)
        if m==428:
            assert 2 in wins
    print('n',n,'LS (1c) first sufficient 428, all m<428 rejected by this criterion; q=2 works.')
    print('minimum certified rejection gap >', min_margin//(S//10**9),'/10^9')

def check_core03():
    T=F(1,8)
    P=T-T*T/2-F(28,3)*T**3
    assert P==F(19,192)
    assert (2*67493339)**2 < 2**54*(1+P)**2
    # At m=53: P(T)<=1/4 for T<=1/4, and for T>=1/4
    # the upper cubic has derivative <=1-(55/2)(1/4)^2<0.
    assert F(1)-F(55,2)*F(1,4)**2<0
    assert F(1,4)-F(55,6)*F(1,4)**3<F(1,4)
    assert 2**53*F(5,4)**2<2**54<(2*67108865)**2
    print('Core03 m=54: T=1/8, P=19/192, strict criterion at upper endpoint PASS.')
    print('Core03 m=53: P<=1/4 and criterion impossible throughout interval (not a lower bound).')

if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions required")
    for n in (67108865,67493339): check(n)
    check_core03()
