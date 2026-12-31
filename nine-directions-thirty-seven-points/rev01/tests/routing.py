"""Exact endpoint checks. Six representatives from E6."""
import sympy as s
import sys,json
from itertools import combinations as C
from collections import Counter
from pathlib import Path
H=Path(__file__).resolve().parents[1]
from eliminate import scalar
def get(n):return json.loads((H/'certificates'/f'decisions{n}.json').read_text())
def proj(a):
    l=s.Matrix([9-2*i for i in a])
    w=(36*s.eye(9)-s.ones(9)).inv()*l
    g=l.dot(w)
    assert min(w)>0 and g<=9
    if g<9:return False
    y=[x-sum(w)/36 for x in list(w)+[0]*27]
    scale=s.ilcm(*(x.q for x in y))
    y=[v*scale for v in y]
    c,d=[i for i,j in Counter(y).most_common(2)]
    f=lambda x:(x-c)**2*(x-d)**2
    lhs=f(sum(v*v for v in y)/scale)
    rhs=sum(f(v) for v in y)
    print('Gram equality, scale',scale,'roots',c,d,'squares',lhs,rhs)
    assert lhs>rhs
    return True
def kernel(S,T):
    A=[]
    for p,t in zip(S,T):
        for i,j in enumerate(p):
            w=[0]*24;w[2*i:2*i+2]=[1,t];w[12+2*j:14+2*j]=[-1,-t]
            A.append(w[2:])
    u,=s.Matrix(A).nullspace()
    v=[0,0]+list(u)
    return [[v[2*i+1]-v[13+2*j] for i,j in enumerate(p)] for p in S]
def e6():
    S=json.loads((H/'certificates/E6.json').read_text())
    assert len(S)==6
    ans=[]
    for p in S:
        for t in C(p,3):
            for a in C(range(6),3):
                assert len({b[i] for b in t for i in a})>3
        x,y=[kernel(p,T) for T in [(0,1,4,9,16),(1,3,8,21,55)]]
        def minors(u,v):
            return [(i,j,str(u[i]*v[j]-u[j]*v[i])) for i,j in C(range(6),2) if u[i]*v[j]!=u[j]*v[i]]
        assert all(not minors(u,u) for u in x)
        ans.append([minors(u,v)[0] for u,v in zip(x,y)])
    print('E6 6 x 10 triple tests, 12 ranks over Q, 30 two-list minors and proportional negative controls OK')
    return ans
def endpoint():
    b=[]
    for r,R,S,z in get(36)['including_moment']:
        if R==12:assert scalar(36,R,S)[1];continue
        if R==8 or S==19 or z.count('1')>=3:continue
        b.append((r,R,S,z))
    c=[u for u in b if not scalar(36,*u[1:3])[1]]
    d=[u for u in c if not proj(list(map(int,u[-1])))]
    print('36 counts',len(get(36)['rules']),len(b),len(c),len(d))
    assert (len(b),len(c),len(d))==(14,8,6)
    assert all(z.count('1')<=2 and z.count('2')>=5 and max(z)<='3' for r,R,S,z in d)
    return [b,c,d]
def dispatch():
    out=[]
    for r,R,S,z in get(37)['remaining']:
        p=z.count('1')
        if (R,S)==(8,16):test='pencil';assert r==3 and p>=2
        elif (R,S)==(9,19):test='contraction';assert r==3
        elif (R,S)==(10,21):test='fifth';assert '2' in z
        elif p>=3:
            test='lines';assert (R,S) in [(8,15),(9,18)]
            if p==3:assert z.count('2')>2 and (R>8 or z.count('2')==6)
            if p==4:assert R>8 or z.count('2')>=2
        else:
            test='sixth';assert R==9 and S in [17,18] and z.count('2')>=9-2*p
        out.append([r,R,S,z,test])
    ct=Counter(x[-1] for x in out)
    print('37 arithmetic hypotheses sent to ordinary proofs',ct)
    assert ct==dict(lines=16,contraction=12,pencil=7,sixth=10,fifth=7)
    return out
a=dict(routes=dispatch(),endpoint=endpoint(),E6=e6())
s=json.dumps(a,indent=1)+'\n'
f=H/'certificates/routing.json'
if '--write' in sys.argv:f.write_text(s)
assert f.read_text()==s
print('PASS. Geometric exclusions remain ordinary proofs.')
