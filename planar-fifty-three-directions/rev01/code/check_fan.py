"""Integer certificates for planar full-activity bounds. Standard library only."""
from math import isqrt, lcm
from fractions import Fraction as F
from pathlib import Path
import json
import sys

PATH = Path(__file__).with_name("fan.json")

def fan(m,r):
    return (m-r+2)*2**(r-1)

def form(m,signed,t,j):
    def x(u): return u*(int(u<=t+2)+int(u<=t))-m*int(u<=t)
    return x(j)+(x(m-j) if signed and 2*j<m else 0)

def multiplicity(m,signed,j):
    return 1+int(signed and 2*j<m)

def generate(m,signed):
    p=m//2 if signed else m
    alpha={}
    if signed and m%4==3:
        alpha[p-1]=F(2,m)
    if not signed:
        alpha[m-1]=F(1,m)
    def cost(j):
        return multiplicity(m,signed,j)-sum((a*form(m,signed,t,j)
                                            for t,a in alpha.items()),start=F())
    for j in range(p,2,-1):
        alpha[j-2]=cost(j)/j
    gamma=cost(2)
    a,b=cost(0)-gamma,cost(1)-gamma
    den=lcm(*(v.denominator for v in (a,b,gamma,*alpha.values())))
    return dict(m=m,signed=signed,den=den,a=int(a*den),b=int(b*den),g=int(gamma*den),
                alpha=[int(alpha.get(t,0)*den) for t in range(m+1)])

def verify(c):
    m,signed,den,a,b,g,alpha=(c[j] for j in ('m','signed','den','a','b','g','alpha'))
    assert type(m)==int and m>=6 and type(signed)==bool
    assert len(alpha)==m+1 and all(type(v)==int and v>=0 for v in (den,a,b,g,*alpha))
    assert den>0
    # independent check by substituting every unsigned or reflected unit vector
    for j in range((m//2 if signed else m)+1):
        u=[int(k==j or signed and k==m-j)for k in range(m+1)]
        U=[sum(h*v for h,v in enumerate(u[:t+1]))for t in range(m+3)]
        H=[sum(u[:t+1])for t in range(m+1)]
        rhs=a*u[0]+b*u[1]+g*H[2]+sum(v*(U[t+2]+U[t]-m*H[t]) for t,v in enumerate(alpha))
        assert rhs==den*sum(u)
    # each possible rank separately
    bounds=[max(fan(m,r),(a+b+g*(m-r+2)+den-1)//den)for r in range(2,m+1)]
    lower=min(bounds)
    lo=isqrt(2**(m+1))//2+1
    hi=min(isqrt(2**(m+2))//2,(lower-1)//2)
    if hi>=lo:
        assert 2**(m+1)<(2*lo)**2<=(2*hi)**2<=2**(m+2)
        assert all(v>2*hi for v in bounds)
    return lower,lo,hi,bounds.index(lower)+2

def main():
    if '--generate' in sys.argv:
        out=[generate(m,signed) for m in range(6,65)for signed in (False,True)]
        PATH.write_text(json.dumps(out,indent=1)+'\n')
    cert=json.loads(PATH.read_text())
    assert [(v['m'],v['signed'])for v in cert]==[(m,s)for m in range(6,65)for s in (False,True)]
    print(' m   n_min   n_max_unsigned   n_max_signed     S_unsigned   S_signed')
    for c,d in zip(cert[::2],cert[1::2]):
        u,lo,x,_=verify(c)
        v,_,y,_=verify(d)
        if max(x,y)>=lo:
            print(f"{c['m']:2} {lo:8} {x if x>=lo else '-':>16} {y if y>=lo else '-':>14} {u:14} {v:10}")
    for i in (0,1,-1):
        x=cert[i].copy()
        x['b']+=1
        try: verify(x)
        except AssertionError: pass
        else: raise RuntimeError("accepted a corrupted certificate")
    print(len(cert),"exact identities and 3 rejection controls passed")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
