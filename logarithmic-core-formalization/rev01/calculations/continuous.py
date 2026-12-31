"""Optimal real direction count on 2n>=16. Fractions and certified log bounds."""
from fractions import Fraction as Q
import json
from pathlib import Path
def log_unit(u):
    assert 1<=u<=2
    z=(u-1)/(u+1)
    L=sum(2*z**(2*j+1)/(2*j+1) for j in range(19))
    return L,L+2*z**39/(39*(1-z*z))
L2,U2=log_unit(Q(2))
def log_pos(t):
    assert t>=1
    e=0
    while t>=2:t/=2;e+=1
    p,q=log_unit(t)
    return p+e*L2,q+e*U2
def run(k,N,M):
    d=k-1
    lo,hi=Q(7*k,2),Q(M)
    assert 2**M<N**k
    def A(x,p):return d*(1+x**k)-p*x*(1-x**d)
    def bracket(p):
        l,u=Q(0),Q(1)
        for _ in range(65):
            t=(l+u)/2
            if 2*t**d<=1 and A(t,p)>0:l=t
            else:u=t
        assert 0<l<u and 2*u**d<=1 and A(l,p)>0>=A(u,p)
        return l,u
    def side(p):
        l,u=bracket(p)
        # Check log(G_N(l^d) / (N lambda(l)^p)) from below
        # with the first J terms. Bound the peak value from above
        # using the infinite sum at u and the denominator at l.
        J=min(18,N)
        s,t=log_pos(2/(1+l**k))
        gmin=(1-l**(d*J))/(1-l**d)
        gmax=1/(1-u**d)
        lower=p*s/k-log_pos(N/gmin)[1]
        upper=p*t/k-log_pos(N/gmax)[0]
        if lower>0:return 1
        if upper<0:return -1
        raise ValueError("need more precision")
    assert side(lo)==-1 and side(hi)==1
    for _ in range(34):
        p=(lo+hi)/2
        if side(p)==1:hi=p
        else:lo=p
    assert side(lo)==-1 and side(hi)==1
    l,u=bracket(hi)[0]-Q(1,10**16),bracket(lo)[1]
    # D(x,p)=A(x,p)-d*N*w^(N-1)*(1+x^k)/G_N(w). It decreases in p.
    assert 0<l<u and 2*u**d<=1 and A(u,lo)<=0
    assert A(l,hi)>d*N*l**(d*min(N-1,24))*(1+l**k)
    print('k,N',k,N,'real rows in',lo,hi,'optimizer in',l,u,'approx',float(lo),float(l))
    return [k,N,*[str(q) for q in (lo,hi,l,u)]]
if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    out=[run(*case) for case in [(2,24,9),(3,646,28),(4,9742,53)]]
    (Path(__file__).resolve().parents[1]/'certificates/continuous.json').write_text(json.dumps(out,indent=1)+'\n')
