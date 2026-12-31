"""Sharper chamber count. Run from the directory with check_fan.py and fan.json."""
from check_fan import verify, PATH, isqrt, json

def chamber(m,r,t):
    h=m-r
    if t>=3:
        # basis through a largest pencil
        z=(t-2)*(h-t+2)
    else:
        z=0
    if t<=6:
        # bad neighbourhood bound via Cauchy-Schwarz
        A=h*(1+isqrt(1+24*max(h-1,0))+1)//2
        z=max(z,(h*(h-1)-A+t-1)//t)
    return 2**(r-2)*(4+2*h+z)

def main():
    cert=json.loads(PATH.read_text())
    assert [(v['m'],v['signed'])for v in cert]==[(m,s)for m in range(6,65)for s in (False,True)]
    vals={}
    for c in cert:
        m,signed=c['m'],c['signed']
        a,b,g,d=(c[x]for x in ('a','b','g','den'))
        B,lo,hi,_=verify(c)
        vals[m,signed]=B
        # smallest possible T is 2 and largest is m-r+2
        # retain only independently verified elementary results for cosets
        def coset(r,t):
            return 2**(r-2)*max([2*t]+[vals[j,signed]for j in range(6,t+1)])
        def lifted(r,t):
            return max(chamber(m,r,t),coset(r,t))
        def dual(r):
            return (a+b+g*(m-r+2)+d-1)//d
        z=min(max(dual(r),min(lifted(r,t)for t in range(2,m-r+3)))for r in range(2,m+1))
        assert z>=B
        hi2=min(isqrt(2**(m+2))//2,(z-1)//2)
        if hi2>=lo and hi2>hi:
            print('signed  ' if signed else 'unsigned',m,'n',lo,hi2,'S>=',z)
            assert 2**(m+1)<(2*lo)**2<=(2*hi2)**2<=2**(m+2)
            assert all(max(lifted(r,t),dual(r))>2*hi2 for r in range(2,m+1)for t in range(2,m-r+3))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions enabled')
    main()
