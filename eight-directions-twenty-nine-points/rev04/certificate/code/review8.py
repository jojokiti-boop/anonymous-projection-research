"""Two rank windows and ordered-pair bounds from the admitted profile table."""
import csv, io, sys
from collections import Counter
from itertools import combinations, product, permutations
from pathlib import Path
if not __debug__:raise SystemExit('No -O')
base=Path(__file__).resolve().parents[1]
def read(name):return list(csv.DictReader((base/'data'/(name+'.csv')).open(encoding='utf-8-sig')))
def emit(name,columns,rows):
    s=io.StringIO()
    writer=csv.writer(s,lineterminator='\n')
    writer.writerow(columns.split())
    writer.writerows(rows)
    file=base/'data'/(name+'.csv')
    if sys.argv[1:]==['--make']:file.write_bytes(s.getvalue().encode())
    assert file.read_bytes()==s.getvalue().encode(),name
b=read('bridge')
def ranks(x):return tuple(int(x['r'+str(i)]) for i in range(1,9))
def rs(x):return int(x['R']),int(x['sigma'])
def n(x):return int(x['N'])
def stage(x):
    R,s=rs(x)
    return x['d']=='2' and 13<=R<=17 and s<=0 and ranks(x)[0]>=R+1-n(x)//2 and not(R>=17 and ranks(x)[0]==R-13)
hi=[x for x in b if stage(x)]
assert hi==[x for x in b if x['route'] in ('H-fourth+strict','equality13','equality14')]
assert [sum(n(x)==N for x in hi) for N in (27,28,29)]==[27,86,185]
assert sum(x['route']=='H-fourth+strict' and n(x)==29 for x in hi)==180
a={rs(x) for x in read('H175') if x['route'] in ('F','E')}
assert a=={rs(x) for x in hi if n(x)==29 and x['sector']=='H'}
u=set(map(rs,hi))
assert u-a=={(13,-1),(13,0)} and len(a)==10
print('High planar applications N=27,28,29: 27,86,185. Domain sizes',len(a),len(u))
# Distribute R-7 units among h-1,e,q,f by three separator positions.
def weak(domain):
    out={}
    for R,s in domain:
        for i,j,k in combinations(range(R-4),3):
            h,e,q,f=i+1,j-i-1,k-j-1,R-5-k
            assert h+e+q+f==R-6 and h>0 and min(e,q,f)>=0
            if (q and not e) or (f and not q):continue
            for ell,B,g in product(range(e+1),(0,1),(0,1)):
                if B>q or g>f or (B and e-ell<5):continue
                if ell==0 and (q>B or g):continue
                if ell-B-g>2-2*h-s:continue
                if g and (e<4 or q<3 or R<15):continue
                tag=('fourth'+str(B) if g else 'aux-tail' if h>1 and f else
                     'q>=2' if q>=2 else 'tail' if f else
                     'single-line' if q and not B and s!=-2 else 'P')
                out[R,s,h,e,q,f,B,g,ell]=tag
    return out
def project(J):
    out=set()
    for (R,s,h,e,q,f,B,g,ell),tag in J.items():
        if tag!='P':continue
        assert f==g==0 and q<=1
        for r,k,k1 in product((5,6),range(6,e+1),range(6,e+1)):
            if k<=k1<=k+q and k<=(r-1)*(r-2)//2 and 1+r+k1<=28-R:
                out.add((R,s,h,e,q,B,k,k1,r))
    return out
J=weak(a);K=weak(u); A=project(J);U=project(K)
def sizes(L,F):return len(L),list(L.values()).count('P'),len(F)
assert sizes(J,A)==(336,51,38) and sizes(K,U)==(356,56,42)
assert J.items()<=K.items() and A<U
for name,G,T in [('H1',J,A),('common',K,U)]:
    print(name,sizes(G,T),sorted(Counter(G.values()).items()))
assert {key for key in K.keys()-J.keys() if K[key]=='P'}=={
 (13,s,1,5,1,0,1,0,0) for s in (-1,0)}|{(13,s,1,6,0,0,0,0,l) for s,l in [(-1,0),(-1,1),(0,0)]}
assert U-A=={(13,s,1,6,0,0,6,6,r) for s,r in product((-1,0),(5,6))}
assert {(R,s,k,k1,r) for R,s,h,e,q,B,k,k1,r in U if k<k1}=={(15,s,6,7,5) for s in (-1,0)}
assert sum(k<k1 for R,s,h,e,q,B,k,k1,r in U)==2
print('P delta 5. Projected delta 4. Unequal projected tuples 2.')
emit('jets','R sigma h e q f b3 g l H1 common disposition',[
 (*w,int(w in J),1,K[w]) for w in sorted(K)])
emit('ranks','R sigma h e q b3 k k1 rprime H1 common sector',[
 (*w,int(w in A),1,'added-equal' if w not in A else 'unequal' if w[6]!=w[7] else 'equal') for w in sorted(U)])
extra=[]
for x in hi:
    R,s=rs(x)
    if (R,s) in a:continue
    assert int(x['S'])==3*R-8+s==sum(ranks(x))<8*4<7*4+8
    extra.append((n(x),R,s,int(x['S']),''.join(map(str,ranks(x))),x['residual29_record'],x['route']))
assert Counter(x[0] for x in extra)=={27:11,28:27,29:49}
assert [(x[0],x[5]) for x in extra if x[5]]==[(N,'37') for N in (27,28,29)]
assert len(set(x[1:5] for x in extra))==49
assert any(x[4]=='12445555' for x in extra)
print('Added applications per cap: 11,27,49. Only focus record 37. Relaxed 12445555 lacks a rank-three mark.')
emit('added','N R sigma S ranks record route',extra)
P=read('proof213')
assert list(map(lambda x:int(x['record']),P))==list(range(1,214))
assert [int(x['record']) for x in P if x['unequal_window']=='1']==list(range(92,134))
y=[x for x in hi if n(x)==29 and rs(x)[0]==15]
assert Counter(rs(x)[1] for x in y)=={-1:10,0:32}
assert {int(x['residual29_record']) for x in y}==set(range(92,134))
assert len({ranks(x) for x in y})==42
assert len([x for x in K.values() if x=='q>=2'])==175
print('Separate count: 42 R=15 rows, IDs 92..133. Conditional S floors 32 and 36 exceed 30 and 31.')
pairs=[]
for R in (10,11,12):
    results=[]
    for x in b:
        r=ranks(x)
        if n(x)!=29 or x['d']!='2' or rs(x) not in [(R,-1),(R,0)]: continue
        v=[4*(R+1-r[i])-2*r[j] for i,j in permutations(range(8),2)]
        assert len(v)==56 and max(v)==v[0]==int(x['F5_rhs'])
        if x['residual29_record']=='9':assert (min(v),max(v))==(20,38)
        results.append((int(x['sigma']),min(v),max(v)))
        pairs.append((R,int(x['sigma']),''.join(map(str,r)),x['residual29_record'],min(v),max(v)))
    vals=[min(z[2] for z in results if z[0]==s) for s in (-1,0)]
    assert vals==[{10:32,11:30,12:34}[R]]*2 and min(z[1] for z in results)=={10:12,11:14,12:16}[R]
    print('R',R,'words',len(results),'min(max) by sigma -1,0',vals,'wrong min(min)',min(z[1] for z in results))
assert len(pairs)==130 and sum(bool(t[3]) for t in pairs)==20
emit('pair_orders','R sigma ranks record min_pair max_pair',pairs)
rank9=[ranks(x) for x in b if n(x)==29 and x['d']=='2' and rs(x)==(9,0) and ranks(x)[0]>=2]
assert {r.count(2) for r in rank9}=={5,6,7}
w=[0,0,1,1,1,0,0,0];r=[2,2,3,3,3,3,3,3]
d=[5-2*x+2*y for x,y in zip(r,w)]
assert sum(r)==3*10-8 and sum(max(0,i) for i in d)==-1+2*sum(w) and 5-sum(w)==2
assert [3*i-2 for i in range(3)]==[-2,1,4]
assert any(n(x)==29 and rs(x)==(18,2) and x['d']=='2' and ranks(x)==(6,)*8 for x in b)
print('Controls: ranks two may occur 5,6,7 times. Degree two allowed at sigma=0 by wedge inequality. Scale exponents -2,1,4. R18 S48 separated.')
print('PASS. Conditional integer windows only. No realization or vanishing of tensors inferred.')
