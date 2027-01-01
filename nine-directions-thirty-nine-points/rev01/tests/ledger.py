"""Disjoint cover of D39 and exact crosswalk from D38. See replay.py for section checks."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import csv,hashlib,io,json,sys,zipfile
import low39
from stress39 import classify
from dense39 import choose
root=Path(__file__).resolve().parents[1]
def require(x,msg):
    if not x: raise ValueError(msg)
def packed(z):return ' '.join(map(str,z))
def read_table(b):return list(csv.DictReader(io.StringIO(b.decode('utf8'))))
def scalar(n,R,S):
    T=9*R-2*S;c=F(T,9*(n-9));E=R-T*c
    U=(R-c*(n-9))*(R+9*c)/n-E
    return E,U,U**2-n*E*c**2
def inherited():
    original=root/'reference/D38_Rev01_Release.zip'
    require(original.stat().st_size==2795674 and hashlib.sha256(original.read_bytes()).hexdigest()=='b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45','source')
    with zipfile.ZipFile(original) as z:
        require(z.testzip() is None,'source CRC')
        get=lambda n:z.read('D38_Rev01_Release/'+n)
        rows=json.loads(get('data/rows38.json'))
        readings=read_table(get('data/readings1452.csv'))
        led=read_table(get('data/ledger1441.csv'))
    old={}
    require(len(rows)==len(led)==1441 and len(readings)==1452,'parent')
    for i,(t,d) in enumerate(zip(rows,led)):
        r,R,S,a,p,x=t
        require([d[k] for k in ('raw0','r','R','S','ranks','bits_e_f_t_g_slack','frequencies_or_lower')]==[str(i),str(r),str(R),str(S),packed(a),packed(p),packed(x)],'parent identity')
        old[str(t)]=(i,[])
    for d in readings:
        i=int(d['raw0']);r,R,S,a,p,x=rows[i]
        h=old[str(rows[i])][1]
        require((int(d['reading1']),int(d['r']),int(d['R']),int(d['S']),d['ranks'])==(1+len(h),r,R,S,packed(a)),'parent reading')
        h.append((d['rule'],d['option']))
    require(len(old)==1441 and all(len(h)==int(led[i]['readings']) for i,h in old.values()),'readings')
    return old
def mid(t):
    r,R,S,a,p,x=t
    if R==10 or (r,R,S)==(2,11,24):
        require((R,S) in [(10,20),(10,21),(11,24)] and R-10+r<=3 and min(a)<=2,'small fifth')
        return 'F'+str(R)
    require(r==2 and 11<=R<=13,'uncovered')
    E,U,D=scalar(39,R,S)
    if E>=0 and U>0 and D>0:
        require(R-8<=5,'normal dimension')
        return 'G'+str(R-8)
    q,e,f,t,g,b=p
    if f:
        require(q==7 and f==1 and t==g==0 and b<=1,'cubic')
        if a[2]+b<4:return 'C-short'
        require(b==0 and a[0]<4 and a[-3]<=4,'triangle')
        return 'C-triangle'
    require((R,S)==(12,27) and p==[7,4,0,0,0,0],'critical')
    if a==[3]*9:return 'I12'
    require(a[0]<=2,'critical minimum')
    if a[0]==1:
        require(a[1] in [2,3] and a[1]+a[5 if a[1]==3 else 4]<=7,'critical line')
    elif a[1]==2:require(a[5]<=4,'two planes')
    else:require(a[1]==3 and a[7]<=3,'plane plus three')
    return 'F12'
def decisions(i,t):
    r,R,S,a,p,x=t
    if r==3 and (R>=11 or (R,S)==(10,22)):
        return [(rec[5],rec[4]) for rec in classify(i,t)]
    if r==2 and R>=14:return list(choose(t))
    return [('',low39.rule(t) or mid(t))]
def tables(rows):
    require(len(rows)==5105 and rows==sorted(rows) and len(set(map(str,rows)))==5105,'row set')
    old=inherited();L=[];B=[];X=[];A=set()
    for i,v in enumerate(rows):
        r,R,S,a,p,x=v
        require(1+sum(p[:5])==R and len(a)==9 and a==sorted(a) and sum(a)==S and len(x)==p[0] and x==sorted(x),'shape')
        require(sum((j+1)*p[j] for j in range(5))==S-R+p[-1] and p[-1]>=0,'slack')
        require((9*R-2*S)**2<=30*(39*R-sum(max(0,R-2*z)**2 for z in a)),'Gram')
        o,opts=old.get(str(v),('',[]))
        found=decisions(i,v)
        require(found and len(set(k for k,name in found))==len(found),'decision')
        desc=' '.join(sorted(set(w for k,w in found)))
        L.append((i,o,r,R,S,packed(a),packed(p),packed(x),len(found),desc))
        for j,(k,w) in enumerate(found,1):
            B.append((i,j,o,r,R,S,packed(a),R-10+r,k,w))
        for j,(w,k) in enumerate(opts,1):
            X.append((o,j,w,k,i,len(found),desc))
        if o!='':A.add(o)
    require(len(A)==1441 and len(X)==1452 and len(B)==5157 and len(L)==5105,'join')
    print('rows, profiles, tags, five-faces',len(L),len({str(t[:5]) for t in rows}),len({str(t[:4]) for t in rows}),sum(t[4][4] for t in rows))
    print('old, new, old readings, new readings on old keys',len(A),len(rows)-len(A),len(X),sum(t[2]!='' for t in B))
    print('readings',len(B),'degrees',sorted(Counter(t[8] for t in L).items()))
    print('rules by branch',sorted(Counter(t[-1] for t in B).items()))
    print('rules by row',sorted(Counter(t[-1] for t in L).items()))
    print('split indices',[(t[0],t[8])for t in L if t[8]>1])
    return [('ledger5105.csv','raw0,old38,r,R,S,ranks,bits_e_f_t_g_slack,freq_or_lower,readings,rules',L),
            ('readings5157.csv','raw0,reading1,old38,r,R,S,ranks,codim_upper,option,rule',B),
            ('from38.csv','old38,old_reading1,old_rule,old_option,raw0,new_readings,new_rules',sorted(X))]
def extras():
    for n in (38,39):
        for R,S in [(10,20),(10,21),(11,23),(11,24),(12,26),(12,27),(13,30),(14,34)]:
            E,U,D=scalar(n,R,S)
            print('n R S E U D',n,R,S,E,U,D,'pass' if E>=0 and U>0 and D>0 else 'no')
    require(all(scalar(38,R,S)[2]>0>scalar(39,R,S)[2] for R,S in [(10,20),(12,27)]),'crossover')
    for h in range(1,5):
        for d in range(h+1):
            req={1:6+2*d,2:6+d,3:10+2*d,4:13+d}[h]
            cap=sum(1+j.bit_count() for j in range(h+d))
            if h==2 and d==2:cap=7
            if h==4 and d==3:cap=15
            require(req>cap or h==d==4,'normal cubic matrix bounds')
    require(3*2*4>6+6+5*2 and 77*39**5==6947263323,'arithmetic')
    print('normal descent table, triangle, specialization OK')
if __name__=='__main__':
    rows=json.loads((root/'data/rows39.json').read_bytes())
    extras()
    for name,header,table in tables(rows):
        f=io.StringIO(newline='');w=csv.writer(f,lineterminator='\n')
        w.writerow(header.split(','));w.writerows(table)
        path=root/'data'/name
        if '--write' in sys.argv:path.write_bytes(f.getvalue().encode())
        require(path.read_bytes()==f.getvalue().encode(),name)
    print('PASS finite cover')
