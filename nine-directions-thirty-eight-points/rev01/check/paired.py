"""Second stress enumeration. Start from actual block ranks, not sorted rho.
No import of check.py, no suffix cost recursion, no sorted-rho search."""
import csv,json,sys
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
from pathlib import Path
from functools import cache

def verify(ok,why):
    if not ok: raise ValueError(why)

def readings(row):
    _,R,S,a,(q,e,f,t,g,b),freq=row
    verify(6<=q<=8 and g==0,'unexpected binary profile')
    # Restricted-growth labels, 0 denotes unused auxiliary bits.
    def choices(seen,word):
        if len(word)==q:
            if seen==6: yield word
            return
        for i in range(0,min(seen+1,6)+1):
            if max(seen,i)+q-len(word)-1>=6:
                yield from choices(max(seen,i),word+[i])
    cap=sorted(a,reverse=True)
    del cap[5]
    cap=cap[2:]
    exits=set()
    for w in choices(0,[]):
        groups=[sorted(y for z,y in zip(w,freq) if z==i) for i in range(1,7)]
        loads=sorted((sum(u) for u in groups),reverse=True)
        if sum(min(c,l) for c,l in zip(cap,loads))<S-R:continue
        verify(q<=7,'multi-bit feasible')
        if q==6:
            exits.add(('ordinary',e,f,t,b))
        elif 0 in w:
            verify(freq[w.index(0)]==b==1,'auxiliary')
            exits.add(('auxiliary',e,f,t,0))
        else:
            p,=[u for u in groups if len(u)==2]
            if min(p)==1:exits.add(('square',e+1,f,t,b+1))
            else:
                verify(min(p)==2 and b==0,'mixed')
                exits.add(('repeated',e,f+1,t,2))
    return {' '.join(map(str,u)) for u in exits}

@cache
def room(k,n):
    if k==0:return True
    for c in range(5,n+1):
        h=c-(k+1)
        if h<=0:continue
        if h==4 and c>7:continue
        if c<=h+sum(bin(i).count("1") for i in range(h)):return True
    return False

def allows(dim,rho):
    z=sum(v==0 for v in rho)
    low=sum(v<=1 for v in rho)
    top=sum(v>=3 for v in rho)
    if dim==6:return top==9
    if dim==5:return low==0 and top>=5
    if dim==4:return z==0 and low<=1 and top>=(4 if low else 1)
    if dim==3:return (z==0 or low==1) and (low<=2 or top>=4)
    if dim==2:return z<=1
    return dim in (0,1)

def audit(a,R,option):
    _,e,f,t,b=option.split()
    demand=sum(a)-R-6-3*int(f)-4*int(t)
    verify(demand==2*int(e)-int(b),'order')
    d=sum(a)+1-2*R
    groups=[list(combinations_with_replacement(range(1,u) if u>1 else [0],n))
            for u,n in sorted(Counter(a).items())]
    tried=passed=0
    relaxed=[]
    for parts in product(*groups):
        tried+=1
        rho=sum(parts,())
        desc=sorted(rho,reverse=True)
        if sum(desc[2:5])+sum(desc[6:])<demand:continue
        passed+=1
        sigma=sorted(u-1-v for u,v in zip(a,rho))
        for dim in range(min(d,6),-1,-1):
            k=d-dim
            if k and sum(s>0 for s in sigma)<5:continue
            if not room(k,sum(sigma)) or not allows(dim,rho):continue
            relaxed.append((k,rho,tuple(sigma)))
            verify(k>sum(sigma[j] for j in [0,1,4,5]),('survivor',a,option,k,rho,sigma))
    return tried,passed,relaxed

raw=json.loads(Path(sys.argv[1]).read_text())
expected=defaultdict(set)
for r in csv.DictReader(Path(sys.argv[2]).open()):
    if r['rule'] in ('no-merge','stress','pairing'):
        z=expected[int(r['raw0'])]
        if r['option_e_f_t_b']:z.add(r['option_e_f_t_b'])
seen=set()
keys=defaultdict(list)
for i,(r,R,S,a,p,x) in enumerate(raw):
    if r!=3 or R<10:continue
    if (R,S) in ((10,20),(10,21),(11,23),(12,27)) and R-7<=5:continue
    seen.add(i)
    verify(i in expected and readings(raw[i])==expected[i],('reading mismatch',i))
    for op in sorted(expected[i]): keys[(tuple(a),R,op)].append(i)
print('partition check indices',len(expected),'empty',sum(not u for u in expected.values()),
      'readings',sum(map(len,expected.values())),'distinct rank/reading keys',len(keys))
verify(seen==set(expected) and len(expected)==809 and sum(map(len,expected.values()))==692 and len(keys)==413,'coverage')
total=passed=relax=0
for key,indices in keys.items():
    n,m,cases=audit(*key)
    total+=n;passed+=m;relax+=len(cases)
    if 898 in indices and key[2].startswith('repeated'):
        print('898 repeated before coordinate-basis bound',len(cases),'sample',cases[:1])
        verify(len(cases)>0,'relaxation not detected')
print('paired rank vectors',total,'passing active bound',passed,
      'before coordinate-basis bound',relax,'after',0)
verify(total==2118049 and relax==147,'paired audit count')
verify(any(s.startswith('auxiliary') for s in readings(raw[1226])),'auxiliary missed')
print('PASS direct block assignment with symmetry only at equal block ranks')
