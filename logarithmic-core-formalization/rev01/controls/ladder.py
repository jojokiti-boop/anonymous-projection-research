#!/usr/bin/env python3
"""Exact finite certificates for the three-term ladder versus the optimized two-term bound.
No sampling is used to rule out the two-term bound. All comparisons use integers or fractions.
"""
import json
from fractions import Fraction as Q

def require(cond, reason):
    if not cond:
        raise ValueError(reason)

def certificate(k,n,m,q):
    N=2*n
    t=Q(1,q)
    d=k-1
    require(k>=2 and m>=k and 0<t<1 and N>=3,'invalid parameters')
    require(2**m < N**k <= 2**(m+1),'wrong F6 ceiling')
    def score(x,y,r):
        # An upper bound on (g_r(a)/lambda(a)^m)^k for all x <= a <= y.
        return sum(y**(j*d) for j in range(r))**k * (2/(1+x**k))**m
    def deriv(x):
        # Log derivative of g_2/lambda^m times (1+x^d)(1+x^k)/x^(d-1).
        return d-m*x-(m-d)*x**k
    require(score(t,t,3)>N**k,'three-term witness fails')
    # d - m x - (m-d)x^k strictly decreases on [0,1]. Its unique zero
    # is the global maximizer. Find the coarsest decimal bracket that suffices.
    scale=1
    for places in range(1,40):
        scale*=10
        lo,hi=0,scale
        while hi-lo>1:
            mid=(lo+hi)//2
            if deriv(Q(mid,scale))>0:lo=mid
            else:hi=mid
        a,b=Q(lo,scale),Q(hi,scale)
        if score(a,b,2) < N**k:
            break
    require(0<a<b<1 and deriv(a)>0>=deriv(b),'bad derivative bracket')
    require(score(a,b,2)<N**k,'insufficient upper bound on the two-term maximum')
    def sign_margin(v):
        # Conservative positive integer measuring the relative kth-power gap times 10^20.
        val=(v*10**20)//(N**k)
        require(val>0,'strict margin too small for displayed precision')
        return val
    return {'k':k,'n':n,'m':m,'N':N,'F6_ceiling':m+1,'t':str(t),'terms_used':3,
            'root_bracket':[str(a),str(b)],'derivative_signs':['positive','nonpositive'],
            'three_term_gain_floor_1e20':sign_margin(score(t,t,3)-N**k),
            'two_term_deficit_floor_1e20':sign_margin(N**k-score(a,b,2))}

if __name__=='__main__':
    examples=[(2,12,9,7),(2,47,13,10),(3,3254,38,19),(3,32787,48,24),(4,8388672,96,32),(5,2901628655222,212,53)]
    rows=[certificate(*case) for case in examples]
    try:
        certificate(2,12,9,2)
    except ValueError as err:
        require(str(err)=='three-term witness fails','unexpected failure')
        neg={'k':2,'n':12,'m':9,'t':'1/2','rejection':str(err)}
    else:
        raise AssertionError('negative control accepted')
    print(json.dumps({'certificates':rows,'negative_control':neg},indent=2))
