"""Independent rational endpoint arithmetic and controls for S2 and N9."""
from fractions import Fraction as Q
from pathlib import Path
import json
def need(x,msg):
    if not x:raise ValueError(msg)
def data(n,c):
    a,b=c*(n-9)/n,-9*c/n
    need(a-b==c,'separation of levels')
    E=9-90*c+9*(n-9)*c*c
    L=n*(Q(9,n)-a)*(Q(9,n)-b)
    return L,E
def proof(n,c):
    L,E=data(n,c)
    return E>=0 and L>E and (L-E)**2>c**2*n*E
need(data(34,Q(1,5))[1]==0 and 504%34==28,'integral correction')
c=Q(5,26)
L,E=data(35,c)
need(proof(35,c) and E==Q(9,26) and 35*E<16 and L>4*c+E==Q(29,26),'quartic')
print('n=35 L',L,'error bound',E,'simple upper bound',4*c+E)
for c in map(Q,[0,1,2]):
    L,E=data(36,c)
    need(E==Q(2,3)+243*(c-Q(5,27))**2,'convex error')
    need(4*(L-E-4*c)==-27+326*c-999*c*c,'quadratic identity')
need(326**2-4*27*999==-1616,'discriminant')
need(not proof(36,Q(5,27)) and not proof(35,Q(0)),'negative controls')
print('n=36 all scales blocked in the N9 scalar implication, discriminant -1616')
cert=json.loads(Path(__file__).with_name('fano.json').read_text())
X,Y=cert['X'],cert['Y']
def ok(t):
    def hist(Z):
        return sorted(x+t*y for x,y in Z)
    return hist(X)==hist(Y)
need(len(X)==len(Y)==30 and all(map(ok,cert['z'])) and not ok(cert['extra']),'direct readback')
print('Two size-30 arrays replayed, ninth control differs')
print('PASS')
