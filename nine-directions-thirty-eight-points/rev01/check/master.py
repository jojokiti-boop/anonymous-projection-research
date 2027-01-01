"""Audit the disjoint assignment of necessary conditions to ordinary lemmas."""
from pathlib import Path
import csv,sys,json,hashlib,platform,zipfile
from collections import Counter,defaultdict
from itertools import product,combinations_with_replacement
from fractions import Fraction as F
base=Path(__file__).resolve().parents[1]
data=base/'data'
def must(x,msg):
    if not x: raise ValueError(msg)
def digest(b):return hashlib.sha256(b).hexdigest()
def reject(f,why):
    try:f()
    except ValueError as e:print("negative control",why,"rejected",e)
    else:raise RuntimeError("escaped "+why)
def scalar(n,R,S):
    T=9*R-2*S
    c=F(T,9*(n-9))
    E=R-T*c
    U=(R-c*(n-9))*(R+9*c)/n-E
    D=U*U-n*E*c*c
    return U,D,U>0 and D>0
def verify_source(origin):
    b=origin.read_bytes()
    print("D37 Rev01",len(b),digest(b))
    must(len(b)==2367800 and digest(b)=='072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a','public bytes')
    with zipfile.ZipFile(origin) as z:
        must(z.testzip() is None,'public CRC')
        ns=z.namelist()
        root='D37_Rev01_Release/'
        h=z.read(root+'SHA256SUMS')
        must(hashlib.sha1(b'blob '+str(len(h)).encode()+b'\0'+h).hexdigest()=='ec2efce46b6be121e89dbf6ce51bd2cac624a9c8','commit manifest')
        rec=[v.split('  ',1)for v in h.decode().splitlines()]
        must(sorted(ns)==sorted([root+'SHA256SUMS']+[root+f for _,f in rec]),'all paths')
        for s,f in rec:must(digest(z.read(root+f))==s,f)
        print('public CRC entries',len(ns),'verified hashes',len(rec),'commit manifest SHA256',digest(h))
        return json.loads(z.read(root+'certificates/rows37.json'))['rows']
def check_equality(a,b):
    must(len(a)==1441 and a==b,'row comparison')
def encode(z):return ' '.join(map(str,z))
def getcsv(file):
    with (data/file).open() as f:return list(csv.DictReader(f))
def section_rows(rows):
    out={}
    for name in ('high.csv','dense.csv'):
        for rec in getcsv(name):
            i=int(rec['raw0'])
            r,R,S,a,p,x=rows[i]
            must(i not in out and [int(rec[k]) for k in ['r','R','S']]==[r,R,S] and rec['a']==encode(a),'section join')
            must((name=='high.csv')==((r==3 and R>=10) or (r==2 and R in (12,13))),'section domain')
            if name=='dense.csv':must(r==2 and R>=19,'dense domain')
            out[i]=rec['rule']
    return out
def branches(rows,records):
    cnt=Counter()
    modes=set()
    for row in records:
        j=int(row['raw0'])
        op=row['option_e_f_t_b']
        must((j,op) not in modes,'duplicated option')
        modes.add((j,op));cnt[j]+=1
        must(row['a']==encode(rows[j][3]),'branch key')
    must(sorted(cnt)==[int(r['raw0']) for r in getcsv('high.csv')],'lost keys')
    must(len(cnt)==1016 and sum(cnt.values())==1026,'lost option')
    return cnt
def classify(row,pre):
    r,R,S,a,(q,e,f,t,g,b),x=row
    w=''.join(map(str,a))
    if R==8:
        must(S in (15,16),'R8')
        if S==16 and a.count(1)<=3:
            must(w in ('112222222','111222223') and r==3,'L4')
            return 'L4'
        must(a.count(1)>=3,'L3')
        return 'L3'
    if R==9:
        if S==19:
            must(r==3 and (q,e,f,t,g,b)==(6,2,0,0,0,0),'contraction')
            return 'N19'
        must(S in (17,18),'R9')
        if a.count(1)>=3:return 'L3'
        must(w in ('112222223','122222222','112222224','112222233','122222223','222222222'),'N6')
        return 'N6'
    if (R,S) in ((10,21),(11,24)) and (r==2 or R==10):
        must((pre=='fifth') if r==3 else pre is None,'referral')
        if a.count(1)>=3:
            must(R==10 and a.count(1)==3 and sum(z<=3 for z in a)>=6,'L3 extended')
            return 'L3'
        must(R-1-(9-r)<=3 and min(a)<=2,'fifth normal')
        if a.count(1)==2:must(sum(z<=3 for z in a)>=4,'two lines')
        elif a.count(1)==1:
            if R==10:must(a.count(2)>=4,'line-plane')
            else:must(a.count(2)>=1 and sum(z<=3 for z in a)>=5,'line-plane')
        else:
            if R==10:must(a.count(2)>=6,'three planes')
            else:must(a.count(2)>=2 and sum(z<=3 for z in a)>=6,'two plus one')
        return 'F'+str(R)
    if pre is not None:
        must(pre!='fifth','unresolved referral')
        return pre
    must(r==2,'unhandled rank')
    if R in (10,11):
        must(scalar(38,R,S)[2] and R-8<=4,'scalar failure')
        return 'fourth4'
    must(14<=R<=18 and q==7 and t==g==0,'C profile')
    if f==1:
        must(b==0 and e>=5 and sum(z>4 for z in a)<=4,'C1')
        if sum(z>=4 for z in a)>=7 and sum(z>4 for z in a)>=3:
            must((e,w) in [(6,'244444555'),(6,'334444555'),(7,'444445555')],'C1 exception')
        return 'C1'
    must(f==2 and ((b==0 and sum(z>=6 for z in a)<=3) or (b==1 and w=='444445555')),'C2')
    return 'C2'
def main():
    print(platform.python_version())
    prev=verify_source(Path(sys.argv[1]))
    rows=json.loads((data/'rows38.json').read_text())
    for path in sys.argv[2:]:
        alt=json.loads(Path(path).read_bytes())
        check_equality(rows,alt)
        print('ordered equality',Path(path).name,len(alt),digest(json.dumps(alt,separators=(',',':')).encode()))
    reject(lambda:check_equality(rows,rows[1:]),'omission')
    reject(lambda:check_equality(rows,rows[1:]+rows[:1]),'rotation')
    for k in [3,4,5,6]:
        old={str(x[:k]) for x in prev}
        new={str(x[:k]) for x in rows}
        must(old<=new,'lost previous row')
        print('prefix length',k,'old',len(old),'new',len(new),'added',len(new-old))
    for n in (37,38):
        print('first Gram',n,42**2,(n-9)*(8*n-236))
        for R,S in ((10,20),(10,21),(11,23),(11,24),(12,27),(13,30)):
            E=R-F((9*R-2*S)**2,9*(n-9))
            if E<0:
                print('Gram first', n,R,S, 'E =', E, '< 0. Infeasible before any real square root. Scalar test skipped.')
                must(n==37 and (R,S)==(11,23) and E==F(-37,252),'negative Gram value')
                continue
            print('scalar n R S E U D two_positive_signs',n,R,S,E,*scalar(n,R,S))
    must(all((9*R-2*S)**2<=261*R for r,R,S,*_ in rows),'Gram before scalar on every retained row')
    must(scalar(37,11,24)[2] and not scalar(38,11,24)[2],'change of sign')
    small=[(d,q,p,t,4*p+8*(q-p)) for d,q,p,t in product(range(4,10),range(5,10),range(1,10),range(1,10))
           if 2*t+2<=p<=q and d<=t+q-p and 6*q-2*p<=38]
    print('F3',small)
    must(len(small)==4 and all(d==t+q-p and cost>=40 for d,q,p,t,cost in small),'essential')
    print('six layers',[v for v in combinations_with_replacement(range(6,9),6) if sum(v)==38])
    pre=section_rows(rows)
    rec=getcsv('branches.csv')
    cnt=branches(rows,rec)
    reject(lambda:branches(rows,rec[1:]+rec[1:2]),'branch substitution')
    result=[]
    oldset={str(x) for x in prev}
    for i,row in enumerate(rows):
        r,R,S,a,p,x=row
        must(sum(a)==S and a==sorted(a) and len(a)==9 and 1+sum(p[:5])==R,'row shape')
        must(sum(i*u for i,u in enumerate(p[:5],1))==S-R+p[5],'slack')
        rule=classify(row,pre.get(i))
        m=cnt.get(i,2 if rule=='D-triangle+quartic' else 1)
        result.append((i,r,R,S,encode(a),encode(p),encode(x),int(str(row) in oldset),pre.get(i,''),m,rule))
    print('complete ledger rows',len(result),'branch records',sum(u[-2] for u in result))
    print('multiple decisions',[(v[0],v[-2])for v in result if v[-2]>1])
    print('final rules',sorted(Counter(u[-1]for u in result).items()))
    print('new cases with density faces',sum(u[5].split()[4]=='1' for u in result))
    with (data/'ledger1441.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['raw0','r','R','S','ranks','bits_e_f_t_g_slack','frequencies_or_lower','in37','sectionRule','readings','final'])
        w.writerows(result)
    print('PASS finite hypotheses. Geometric exclusions require the ordinary proof.')
if __name__=='__main__':main()
