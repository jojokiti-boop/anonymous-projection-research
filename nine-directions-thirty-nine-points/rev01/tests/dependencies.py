"""Check counts and finite domain of the dependency index against both ledgers."""
from collections import defaultdict,Counter
from pathlib import Path
from math import prod
import csv
p=Path(__file__).resolve().parents[1]
def get(path):
    with (p/path).open() as f:return list(csv.DictReader(f))
def check(v,s):
    if not v:raise ValueError(s)
def routine(deps):
    b=get('data/readings5157.csv')
    ledger=get('data/ledger5105.csv')
    e=defaultdict(set);c=Counter();w=set()
    for x in b:
        t=x['rule']
        c[t]+=1;e[t].add(int(x['raw0']))
        if t in ('K-skew','K-groups','K-order'):
            w.add((x['R'],tuple(map(int,x['ranks'].split()))))
    check(len(w)==84 and sum(prod(max(1,a-1)for a in v)for R,v in w)==5045714,'labelled counts')
    check(set(c)=={v['exit_or_step'] for v in deps[1:-3]} and len(c)==31==len(deps)-4,'names')
    for v in deps[1:-3]:
        t=v['exit_or_step']
        check(int(v['assigned_readings'])==c[t] and int(v['distinct_raw_touched'])==len(e[t]),t)
    check(len(b)==int(deps[-3]['assigned_readings'])==5157 and len(ledger)==int(deps[-3]['distinct_raw_touched'])==5105,'union')
    check(len(set().union(*e.values()))==5105,'cover')
    check(Counter(int(r['readings']) for r in ledger)=={1:5065,2:30,3:8,4:2},'reading histogram')
    check(sum(t['old38']!='' for t in b)==1443 and sum(t['old38']=='' for t in b)==3714,'old keys')
    check(sorted(int(t['raw0']) for t in ledger if t['readings']=='4')==[461,477],'large splits')
    check(sum(c[t]for t in c if t.startswith('K-'))==2365,'stress size')
    check(sum(c[t]for t in ['L3','L4','N19','N6'])==156,'line or small size')
    check(sum(c[t]for t in ['G3','G4','G5','F10','F11','F12','I12','C-short','C-triangle'])==382,'middle size')
if __name__=='__main__':
    src=get('Dependencies.csv')
    routine(src)
    try:routine(src[:1]+[dict(src[1],assigned_readings='85')]+src[2:])
    except ValueError:print('PASS 31 exits and 5,045,714 labelled candidates; altered count rejected')
    else:raise RuntimeError('negative control')

