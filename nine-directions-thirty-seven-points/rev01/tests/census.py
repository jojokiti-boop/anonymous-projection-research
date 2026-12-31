"""Five matchings on six labels per side. Enumerate the reduced squares.

The missing matching labels the negative side. The five measured matchings
can be ordered by their value at zero. For ordered generic nodes we may make
any of the 5! substitutions, after permuting their names correspondingly.
The ranks in this script are ranks at a specialization.
"""
import argparse
from itertools import permutations
from math import isqrt
import json
from pathlib import Path
from ledger import need

P = 10007
T = (0,1,13,37,101)
E6 = Path(__file__).resolve().parents[1]/"certificates"/"E6.json"

def squares():
    perms = [[] for _ in range(6)]
    for p in permutations(range(6)):
        if all(i!=x for i,x in enumerate(p)):
            perms[p[0]].append((p,sum(1<<(6*i+x) for i,x in enumerate(p))))
    def place(taken, prefix):
        if len(prefix) == 5:
            yield prefix
            return
        for p,code in perms[1+len(prefix)]:
            if not code & taken:
                yield from place(taken|code, prefix+(p,))
    yield from place(0, ())

def matrix(square,nodes):
    for p,t in zip(square,nodes):
        for i,j in enumerate(p):
            x = [0]*24
            x[2*i:2*i+2] = [1,t]
            x[12+2*j:14+2*j] = [-1,-t]
            yield x[2:]

def echelon(square,nodes):
    basis = {}
    for x in matrix(square,nodes):
        for j in range(22):
            c = x[j]%P
            if c==0:
                continue
            if j not in basis:
                inv = pow(c,-1,P)
                basis[j] = [(a*inv)%P for a in x]
                break
            y = basis[j]
            for i in range(j+1,22):
                x[i] = (x[i]-c*y[i])%P
    if len(basis)!=21:
        return len(basis),None
    v = [1]*22
    for j in sorted(basis,reverse=True):
        v[j] = -sum(basis[j][i]*v[i] for i in range(j+1,22))%P
    need(all(sum(a*b for a,b in zip(row,v))%P==0 for row in matrix(square,nodes)),
         "incorrect echelon witness")
    return 21,[0,0]+v

def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    write = ap.parse_args().write
    need(all(P%j for j in range(2,isqrt(P)+1)), "nonprime")
    seen, exceptional = set(),[]
    for sq in squares():
        seen.add(sq)
        rank,v = echelon(sq,T)
        if rank == 22: continue
        need(rank==21, "unexpected rank")
        for t in T:
            left = [(v[i]+t*v[i+1])%P for i in range(0,12,2)]
            right = [(v[i]+t*v[i+1])%P for i in range(12,24,2)]
            need(sorted(left)==sorted(right) and len(set(left))==6, "non-simple projections")
        exceptional.append(sq)
    need(len(seen)==9408 and len(exceptional)==6,"census counts")
    raw = json.dumps(exceptional,separators=(",",":"))+"\n"
    if write: E6.write_bytes(raw.encode("ascii"))
    need(raw.encode("ascii")==E6.read_bytes(),"E6 representatives")
    print("E6 reduced squares",len(seen),"mod",P,"nodes",T)
    print("rank 22 at this specialization",len(seen)-6,"rank 21",len(exceptional))
    print("six rank-21 kernels checked directly, all five projections simple on both sides")
    low,_ = echelon(exceptional[0],(1,)*5)
    need(low<21,"coincident node control")
    print("E6 negative control rejected five equal nodes, rank",low)
    print("PASS. Full rank at one node list certifies generic full rank for the 9402 squares.")
if __name__=="__main__":
    run()
