#!/usr/bin/env python3
"""Exact certificates for the layer and binary-face arguments. Python 3.10+."""
import csv, io, sys
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

if not __debug__: raise SystemExit('omit -O and -OO')
if sys.argv[1:] not in ([], ['--emit']): raise SystemExit('usage: audit.py [--emit]')
def table(name, header, rows):
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    data = out.getvalue().encode('ascii')
    path = Path(__file__).resolve().parents[1]/'data'/(name+'.csv')
    if sys.argv[1:]: path.write_bytes(data)
    assert path.read_bytes() == data, name
    print('PASS', name+'.csv', len(rows), 'rows')

F = [sum(bin(i).count('1') for i in range(n)) for n in range(45)]
assert all(2*F[i] <= 5*i for i in range(43))
assert F[42:] == [105,108,112] and 2*F[43] > 5*43
print('PASS centered range through 42. REJECT extending 2F(u) <= 5u to 43, F(43) = 108.')
layers = []
for p,N,gaps in [(6,7,[40,70,64]), (7,11,[32,85,88,93,32,109,120])]:
    assert all(2*F[i] < (p-2)*i for i in range(1,2*N+1))
    checks = []
    for r in range((p+2)//2,N):
        a = p*r - 2*(r+F[r])
        b = p*(N-p)*r
        assert a>0 and a*a>b
        checks.append(a*a-b)
        layers.append((p,N,r,F[r],a,a*a,b,a*a-b))
    assert checks==gaps
    print('PASS p N', p,N,'excesses',*checks)
table('layers','p N R F minT square rhs gap',layers)
assert [(9-p)*k for p,k in enumerate([5,6,8,12],4)] == [25,24,24,24]
print('PASS layer minima 25 24 24 24. Incidence bound gives',58-2*(8-3),'chambers.')

tri = [0,0,0,1,1,2,4,4,5,7]
H = F[1:7]
assert H == [0,1,2,4,5,7]
assert all(H[i+j]>=H[i]+H[j] for i in range(6) for j in range(6-i))
def four(r,s,t,w):
    if r<16:return (None,None,None,None,None,'size')
    cap = 2*(s-r+10)//3 + H[r-16]
    if cap<s-r:return (cap,None,None,None,None,'outside')
    assert r==21 and 60<=s<=62
    m = s-r-H[r-16]
    first = s-m-2*((m+3)//4)
    if s>60:
        assert first==10<r-10
        return (cap,m,first,None,None,'pair')
    g = 10*t+8*(2*r-2*first)-2*81-6*25
    assert first==12 and g==312>w
    return (cap,m,first,g,g-w,'Gram')
def no_four(r,s,t,w):
    q,e = s-3*r+8,4*r-15-s
    assert 1<=q and e<=9
    choices = [(m,k,r-1-m-k) for m in range(6,r) for k in range(r-m)
               if 2*(r-1)+r-1-m-k-m>=s-r and r-1-m-k<=tri[k]]
    assert bool(choices)==(e>=0 and tri[e]>=q)
    a = (q,e,tri[e] if e>=0 else None)
    if not choices:return a+(None,None,None,'edges' if e<0 else 'triangles')
    if r in (16,19):
        c = 5 if r==16 else 6
        assert all(max(0,b)**2>=2*c*b-c*c+1 for b in range(-r,r+1,2))
        g = 2*c*t-8*(c*c-1)
        assert g==(228 if r==16 else 272) and g>w
        return a+(None,g,g-w,'parity')
    assert choices==[(6,e,q)] and 6+2*e+3*q==s-r
    if q==4:
        first = s-6*7
        if r==17:
            assert first==5<r-10
            return a+(first,None,None,'K4 pair')
        g = 8*t+12*(2*r-2*first)-2*100-6*16
        assert r==18 and first==8 and g==296>w
        return a+(first,g,g-w,'K4 Gram')
    x = 5*r-2*(s-3*9)
    g = Q(x*x,5)
    assert q==5 and x=={20:40,21:39}[r] and g>w
    return a+(None,g,g-w,'frequency 9')
rows = []
for r in range(5,22):
    L = 4*r-isqrt(28*r)
    assert 4*r>r+F[r]
    for s in range(1,r+F[r]+1):
        t = 8*r-2*s
        assert (t*t<=112*r)==(L<=s)
        if s<L:continue
        w = 22*r-Q(t*t,14)
        rows.append((r,s,t,w,s-r)+four(r,s,t,w)+no_four(r,s,t,w))
assert len(rows)==55
assert [v[:2] for v in rows if v[10] in ('Gram','pair')]==[(21,60),(21,61),(21,62)]
assert [v[:2] for v in rows if v[-1] not in ('edges','triangles')]==[
    (16,43),(17,47),(18,50),(19,53),(20,57),(21,60)]
table('graph_proof','R S T W U four_upper M_min four_pair_max four_G_min four_G_gap four_reason '
      'min_triples max_edges triangle_upper no4_pair_max no4_G_min no4_G_gap no4_reason',rows)
print('PASS both branches of all 55 pairs. Gram margins for the final inequalities:')
for v in rows:
    for tag,k in [('four',9),('no4',-2)]:
        if v[k] is not None:print(tag,*v[:2],v[k])
