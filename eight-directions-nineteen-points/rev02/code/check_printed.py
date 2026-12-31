#!/usr/bin/env python3
"""Read numerical TeX table cells. Independent ordered-composition calculation."""
from pathlib import Path
from itertools import accumulate
from fractions import Fraction as Q
import re, csv
base=Path(__file__).resolve().parent.parent
def check(x,where):
    if not x: raise AssertionError(where)
def tables(src):
    out=[]
    for s in re.findall(r'\\midrule(.*?)\\bottomrule',src,re.S):
        out.append([[c.strip().strip('$') for c in row.split('&')] for row in s.split(r'\\') if row.strip()])
    return out
F=[0]+list(accumulate(bin(i).count('1') for i in range(38)))
def best(e,limit):
    # Break between consecutive tokens or keep them together, using all 2^(e-1) masks.
    vmax=0
    for mask in range(1<<(e-1)):
        total=0
        start=0
        for stop in range(1,e+1):
            if stop<e and not (mask & (1<<(stop-1))): continue
            b=stop-start
            if b>limit: break
            total+=F[b]
            start=stop
        else:
            vmax=max(vmax,total)
    return vmax
def low(n,r):
    # 8R-2S is even. Find the largest nonnegative half within the bound.
    return 4*r-max(j for j in range(4*r+1) if j*j<=2*(n-8)*r)
def cells(src):
    ranks,weighted,joint,appendix=tables(src)
    check([int(r[0]) for r in appendix]==list(range(2,19)),"missing appendix size")
    gaps={}
    for r,*row in appendix:
        r=int(r)
        check(len(row)==17 and all(z=='' for z in row[r-1:]),"blank cells")
        for e in range(1,r):
            x=F[r]-F[r-e]-e-best(e,r-e)
            check(x==int(row[e-1]),("gap",r,e))
            gaps[r,e]=x
    check([int(r[0]) for r in ranks]==list(range(5,19)),"missing rank")
    for r,l,m,h,e,d,_ in ranks:
        r=int(r)
        check(l==('---' if r==18 else str(low(18,r))),("18",r))
        check(int(m)==low(19,r) and int(h)==r+F[r],("19",r))
        if int(m)>int(h):
            check(d==e=='---',"early exclusion")
            continue
        check(int(d)==int(h)-int(m),"loss")
        for z in range(int(d)+1):
            check([i for i in range(1,r) if gaps[r,i]<=z]==list(map(int,e.split(','))),"E")
    with (base/'data'/'outcomes.csv').open() as f:
        report={(x['R'],x['S']):x for x in csv.DictReader(f) if x['gap']}
    for tab in (weighted,joint):
        check(len(tab)==4 and {(v[0],v[1]) for v in tab}==set(report),"hard rows")
    for r,s,t,k,a,L,U,G in weighted:
        row=report[r,s]
        check(int(t)==8*int(r)-2*int(s),"T")
        check([int(x) if x!='---' else 0 for x in [k,a]]==[int(row[x]) for x in ('high_count','high_rank')],"highs")
        check([Q(x) for x in [L,U,G]]==[Q(row[x]) for x in ['needed','budget','gap']],"trace table")
    for r,s,p,d,e,b,B in joint:
        row=report[r,s]
        check(p==row['low_cutoff'] and d==row['loss'] and B==row['secondary_S_lower'],"joint table")
        check(int(b)==int(s)-int(r) and [int(e)]==[int(i) for i in row['E'].split() if int(i)<=int(p)+int(d)],"low frequency")
    print("PASS TeX: 153 nonblank gaps, triangular blank cells, 14 rank rows, 4+4 final exclusions.")
    print("PASS exhaustive ordered composition masks:",sum(1<<(e-1) for r,e in gaps))
if __name__=="__main__":
    src=(base/"paper"/"8D19.tex").read_text()
    cells(src)
    try: cells(src.replace('5 &10&10&10','5 &10&11&10'))
    except AssertionError: print("REJECT altered printed rank-five minimum.")
    else: raise AssertionError("mutation accepted")
