"""Verify finite premises for the analytic reductions after profile enumeration."""
import json,sys
from pathlib import Path
from collections import Counter
from itertools import combinations as ch
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'base'))
from check_plane import need

def check(data):
    survivors=set()
    tally=Counter()
    for cap,R,S,a,(q,e,f,t,k,b),freq in data:
        r=2 if cap==2 else 3
        p=9-r
        pair=(R,S)
        need(k==0 and b<=1 and p<=q<=7,'bit shape')
        if q>p:
            y=a[:3]+a[4:7]
            need(b==0 and r==3,'extra bit')
            if R==23:
                need(sum(v>=8 for v in y)<4 and max(y)<16 and t==1,'quartic r3')
                tally['quartic r3']+=1;continue
            # a high bit with frequency d needs a low bit with frequency >=d.
            need(y[-1]<4 or (f==1 and freq in [[1,1,2,2,4,4,4],[1,1,1,1,4,4,4]] and y[-1]<=4),'extra bit profiles')
            q-=1;e+=1;b=1
        need(q+e+f+t+1==R and q+2*e+3*f+4*t-b==S-R,'ordinary weights')
        if t:
            need(r==2 and R==23 and not b and min(a)<8,'quartic r2')
            why='quartic r2'
        elif f>=4:
            need(r==3 and not b and (R,S,e,f,a) in [(21,59,10,4,[6]*4+[7]*5),(27,81,12,8,[9]*9)],'dense')
            why='dense'
        elif f==2:
            need(r==3 and sum(v+b>=6 for v in a)<=3,'dim two')
            why='two cubes'
        elif f==1:
            if r==2:
                need(not b and sum(v>=4 for v in a)<7,'r2 cubic')
            elif b:
                need(max(a)<=4 and sum(v==4 for v in a)<=5,'loose cubic')
            elif sum(v>=4 for v in a)>=8:
                need(a==[3]+[4]*8 or a==[3]+[4]*5+[5]*3,'r3 cubic')
                need(e>=6,'second rank')
            why='one cubic'
        else:
            need(not f,'three cubes')
            if pair==(12,27):why='trace'
            elif pair==(8,16):
                need(r==3 and e==1 and not b and 2<=a.count(1)<=5,'single stress')
                why='single stress'
            elif pair==(9,18) and a.count(1)==3:
                need(a==[1]*3+[2]*3+[3]*3,'triple coset')
                why='three ones'
            elif pair==(8,15):
                need(a in [[1]*5+[2]*2+[3]*2,[1]*4+[2]*4+[3],[1]*3+[2]*6],'coset')
                why='coset'
            elif r==3 and e>=2 and (b==0 or e>=3):
                need(S-9-3*e+b<=4,'stress injection')
                d=S-2*R+1
                if d==6:need(min(a)<=3,'stress 6')
                elif d==5:need(min(a)<=2 or a.count(3)>=8,'stress 5')
                elif d==4:need(1 in a or a.count(2)>=2,'stress 4')
                elif d==3:need((1 in a and sum(v<=2 for v in a)>=2) or (a.count(2)>=3 and (a.count(2)>=6 or max(a)<=3)),'stress 3')
                elif d==2:
                    if pair==(9,19):
                        need(a.count(1)>=2 or a in [[1]+[2]*7+[4],[1]+[2]*6+[3]*2,[2]*8+[3]],'stress 2')
                    else:
                        need(pair==(10,21),'stress 2 w/slack')
                        if a.count(2)<=6:
                            need(a in [[1]+[2]*4+[3]*4,[2]*6+[3]*3],'exception')
                            survivors.add((r,R,S,tuple(a)));continue
                else:raise ValueError('stress d')
                why='stress'
            else:
                need(pair in [(8,16),(9,18),(10,21),(11,24)],'exception list')
                survivors.add((r,R,S,tuple(a)));continue
        tally[why]+=1
    print('subcases (raw rows)',sorted(tally.items()))
    for r,R,S,a in sorted(survivors):print(r,R,S,''.join(map(str,a)))
    return sorted(survivors)
if __name__=='__main__':
    rows=json.loads((root/'raw.json').read_text())['survivors']
    results=check(rows)
    for i in [0,-1]:
        import copy
        z=copy.deepcopy(rows[i]);z[4][-1]=2
        try:check([z])
        except ValueError as err:need(str(err)=='bit shape','wrong rejection')
        else:raise ValueError('false positive')
    raw=json.dumps(results,separators=(',',':'))+'\n'
    path=root/'remaining.json'
    if '--generate' in sys.argv:path.write_text(raw)
    need(path.read_text()==raw,'residual mismatch')
    print('PASS controls and residual',len(results))
