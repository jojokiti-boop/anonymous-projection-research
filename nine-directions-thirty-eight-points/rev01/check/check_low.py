"""Local finite parts for the low-rank argument. Python 3.10+, no third-party imports.
Argument = path to D37 Rev01 release directory. The E6 classification itself is inherited.
"""
import hashlib
import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

def insist(ok, why):
    if not ok:
        raise ValueError(why)

def residual(square, nodes):
    # Pin X^+_0=Y^+_0=0. Consecutive columns are all X's, then all Y's, skipping the pin.
    rows = []
    for p,t in zip(square,nodes,strict=True):
        for i,j in enumerate(p):
            row = [0]*22
            if i:
                row[i-1], row[10+i] = 1, t
            row[5+j], row[16+j] = -1, -t
            rows.append(row)
    mat = [list(map(Q,row)) for row in rows]
    piv = []
    for k in range(22):
        i = len(piv)
        h = next((v for v in range(i,len(mat)) if mat[v][k]),None)
        if h is None:
            continue
        piv.append(k)
        mat[h],mat[i] = mat[i],mat[h]
        mat[i] = [x/mat[i][k] for x in mat[i]]
        for v in range(len(mat)):
            if v != i and mat[v][k]:
                mat[v] = [x-mat[v][k]*y for x,y in zip(mat[v],mat[i])]
    insist(len(piv)==21, 'pin rank '+str(len(piv)))
    f, = set(range(22))-set(piv)
    sol = [0]*22
    sol[f] = 1
    for i,j in enumerate(piv):
        sol[j] = -mat[i][f]
    insist(all(sum(a*b for a,b in zip(row,sol)) == 0 for row in rows),'nonzero residual')
    Y = [0]+sol[11:]
    disp = [[Y[i]-Y[6+j] for i,j in enumerate(p)] for p in square]
    insist(all(all(row) for row in disp),'zero signed displacement')
    return disp

def trial(square, A, B):
    x,y = residual(square,A),residual(square,B)
    ans = []
    for a,b in zip(x,y):
        zero = [(i,j) for i,j in combinations(range(6),2) if a[i]*b[j]==a[j]*b[i]]
        insist(sorted(i for ij in zero for i in ij)==list(range(6)),'zero minor graph is not a matching')
        ans.append(' '.join(str(i)+str(j) for i,j in zero))
    return ans

def parts(n,small=1):
    if not n:
        yield ()
    for m in range(small,n+1):
        for p in parts(n-m,m):
            yield (m,)+p

def types(q,d):
    # z zero columns and groups of equal or opposite nonzero columns.
    k=q-d-1
    for z in range(q-k+1):
        for groups in parts(q-z):
            if len(groups)>=k:
                yield z,groups,sum(i*i//4 for i in (z,)+groups)

def check():
    src=Path(sys.argv[1])/'certificates'/'E6.json'
    raw=src.read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    insist(sha=='9f16af756d87ec7574195e829c5d34a5c81e54faf523593e829eedd11ab14c74','E6 input changed')
    patterns=json.loads(raw)
    print('E6 input SHA-256',sha)
    A,B=(0,1,4,9,16),(1,3,8,21,55)
    print('exact rational row reductions, nodes',A,B)
    for i,square in enumerate(patterns):
        print('pattern',i,'row-wise zero minors',trial(square,A,B))
    print('PASS 12 pinned ranks 21, 30 displacement tests, three disjoint zero pairs in each')
    for a,b,reason in [(A,A,'zero minor graph'),(A,(1,)*5,'pin rank')]:
        try:
            trial(patterns[0],a,b)
        except ValueError as err:
            insist(str(err).startswith(reason),'unrelated rejection')
            print('control rejected',a,b,err)
        else:
            raise AssertionError('control escaped')
    for q,d,target,expected in [(9,5,12,[(0,(1,1,7),12)]),(11,6,24,[]),(12,6,15,[(0,(1,1,1,1,8),16)])]:
        vals=list(types(q,d))
        out=[t for t in vals if t[2]>=target]
        print('q,d',q,d,'partitions',len(vals),'max',max(t[2] for t in vals),'threshold',target,'passing',out)
        insist(out==expected,'Gale bound')
    for R in [7,8,9]:
        budgets=[]
        for p in range(5,10):
            for s in range(3,min(p,R)+1):
                if s==3 and p>5:
                    continue
                per=9 if s==3 else (p-s+2)*2**(s-2)
                budgets.append(per*(R+1-s))
        print('R',R,'minimum for at least five lines',min(budgets))
        insist(min(budgets)>38,'chambers')
    print('PASS finite low-rank subchecks only')

if __name__=='__main__':
    check()
