"""Separate join by keys and proof prerequisites. No imports of any generator or sibling."""
import csv,json,zipfile,io
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations_with_replacement
p=Path(__file__).resolve().parents[1];d=p/'data'
def require(o,m):
    if not o:raise ValueError(m)
def read(x):
    with (d/x).open() as f:return list(csv.DictReader(f))
def key(t):return json.dumps(t,separators=(',',':'))
def one(row):
    r,R,S,a,(q,e,f,t,g,b),x=row
    m=a.count(1)
    if R==8 and S==16 and m<4:
        require(r==3 and a in [[1,1]+[2]*7,[1]*3+[2]*5+[3]],'L4')
        return 'L4'
    if m>=4:return 'L3'
    if (R,S)==(9,19):
        require(r==3 and q==6 and e==2 and b==0 and sum(z>2 for z in a)<5,'N19')
        return 'N19'
    if m==3:
        require((R,S)==(8,15) and a[3:]==[2]*6 or R>=9 and a[5]<=R-7,'L3')
        return 'L3'
    if R==9:
        require(S in [17,18] and a.count(2)>=5,'N6')
        return 'N6'
    if (R,S) in [(10,20),(10,21),(11,24)]:
        require(R+r<=13 and a[0]<=2,'F small')
        require([a[5]<=(2 if R==10 else 3),a[4]<=(2 if R==10 else 3),a[3]<=3][m],'F ranks')
        return 'F'+str(R)
    require(r==2 and 11<=R<=13,'domain')
    if (R,S) in [(11,23),(12,26),(13,30)]:
        # E = en/270, U = un/(270^2*39)
        v=9*R-2*S; en=270*R-v*v; un=(270*R-30*v)*(270*R+9*v)-39*270*en
        require(en>=0 and un>0 and un**2>39**3*270*en*v*v,'G')
        return 'G'+str(R-8)
    require(q==7 and not (t or g),'seven slopes')
    if f==1:
        require(b<=1,'repetition')
        if sum(w+b>=4 for w in a)<7:return 'C-short'
        require(not b and max(a[:7])<=4 and min(a)<4,'bipartite')
        return 'C-triangle'
    require((R,S,e,f,b)==(12,27,4,0,0),'critical 12')
    if max(a)<=3:return 'I12'
    # load on the sum of the first two, keeping only candidates of affordable dimension
    u=sum(a[:2]); affordable=sum(t<=8-u for t in a[2:])
    require(u in (3,4,5) and affordable>{3:2,4:3,5:5}[u],'critical triple')
    return 'F12'
def audit(C,L,X):
    raw=json.loads((d/'rows39.json').read_bytes())
    with zipfile.ZipFile(p/'reference/D38_Rev01_Release.zip') as z:
        old=json.loads(z.read('D38_Rev01_Release/data/rows38.json'))
        earlier=csv.DictReader(io.StringIO(z.read('D38_Rev01_Release/data/readings1452.csv').decode()))
    where={key(x):i for i,x in enumerate(raw)}
    require(len(where)==len(raw)==len(L)==5105,'row keys')
    back={where[key(x)]:str(i) for i,x in enumerate(old)}
    cert=defaultdict(set)
    for v in read('dense.csv'):cert[int(v['raw0'])].add((v['branch'],v['rule']))
    for v in read('stress39.csv'):cert[int(v['raw0'])].add((v['reading'],v['rule']))
    needed=set()
    for i,row in enumerate(raw):
        r,R,S,a,h,x=row
        if (r==2 and R>=14) or (r==3 and (R>=11 or (R,S)==(10,22))):
            needed.add(i)
        else:require(i not in cert,'disjoint')
    require(needed==set(cert),'sections')
    for i in set(range(len(raw)))-needed:cert[i].add(('',one(raw[i])))
    obs=defaultdict(list)
    for v in C:
        i=int(v['raw0']);r,R,S,a,h,x=raw[i]
        require(v['old38']==back.get(i,'') and [*map(int,[v['r'],v['R'],v['S'],v['codim_upper']])]==[r,R,S,R+r-10] and list(map(int,v['ranks'].split()))==a,'branch key')
        require(int(v['reading1'])==1+len(obs[i]),'number')
        obs[i].append((v['option'],v['rule']))
    for i,v in enumerate(L):
        r,R,S,a,h,x=raw[i]
        require(set(obs[i])==cert[i] and len(obs[i])==len(cert[i]),'split or exit')
        require(int(v['raw0'])==i and v['old38']==back.get(i,'') and int(v['readings'])==len(obs[i]),'raw')
        require([int(v['r']),int(v['R']),int(v['S']),*[list(map(int,v[t].split())) for t in ('ranks','bits_e_f_t_g_slack','freq_or_lower')]]==raw[i],'row payload')
        require(sorted(set(y for x,y in obs[i]))==v['rules'].split(),'summary')
    E=Counter()
    for v in earlier:
        j=v['raw0'];i=where[key(old[int(j)])]
        E[j,v['reading1'],v['rule'],v['option'],str(i),L[i]['readings'],L[i]['rules']]+=1
    require(E==Counter(tuple(x.values()) for x in X) and sum(E.values())==1452,'crosswalk')
def spec(radix,power):
    require(radix>max(b-1 for b in range(1,40)) and 2**power>max(2**(2*b-2) for b in range(1,40)),'specialization')
    require(power*radix**5==6947263323,'maximum exponent')
def reject(fn,*args):
    try:fn(*args)
    except ValueError as e:print('rejected',e);return
    raise RuntimeError('negative control escaped')
if __name__=='__main__':
    C,L,X=map(read,['readings5157.csv','ledger5105.csv','from38.csv'])
    audit(C,L,X)
    for ix,tag in [('348','2+2'),('3410','mixed')]:
        i=next(j for j,v in enumerate(C) if (v['raw0'],v['option'])==(ix,tag))
        reject(audit,C[:i]+C[i+1:],L,X)
        reject(audit,C[:i]+[dict(C[i],rule='G5')]+C[i+1:],L,X)
    reject(audit,C,L[:-1]+L[-2:-1],X)
    reject(audit,C,L,X[:-1]+X[:1])
    spec(39,77);reject(spec,38,77);reject(spec,39,76)
    H=[h for h in combinations_with_replacement(range(5),9) if sum(h[:7])>=8 and h[8]>=3]
    require(min(map(sum,H))==13 and all(h[7]==2 for h in H if sum(h)==13),'residues')
    require(3+2+2==sum(i.bit_count() for i in range(6)) and 3>2,'bit weight')
    print('PASS independent join, residue bounds and transfer guards')
