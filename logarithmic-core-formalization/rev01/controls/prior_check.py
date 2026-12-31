#!/usr/bin/env python3
"""Independent finite checks and integer certificates for prior.md. Python standard library."""
import itertools as it
import json
from math import prod
from fractions import Fraction

P = ((1,0),(0,1),(1,1),(2,0),(2,1))
Q = ((0,0),(1,0),(0,1),(2,0),(1,1))
G = ((0,0,0,0,0,0,0,0,1,0),
     (0,0,0,0,1,0,0,0,0,0),
     (0,0,-1,0,0,0,0,0,0,1),
     (-1,0,0,0,0,1,0,0,0,0),
     (0,-1,0,0,0,1,0,0,0,0))

def check(claim, message):
    if not claim:
        raise AssertionError(message)

def rank(rows):
    matrix = [[Fraction(x) for x in row] for row in rows]
    r = 0
    for j in range(len(matrix[0])):
        for i in range(r,len(matrix)):
            if matrix[i][j]:
                matrix[r],matrix[i] = matrix[i],matrix[r]
                matrix[r] = [x / matrix[r][j] for x in matrix[r]]
                for k in range(r+1,len(matrix)):
                    matrix[k] = [x - matrix[k][j]*y for x,y in zip(matrix[k],matrix[r])]
                r += 1
                break
    return r

def support(P,Q):
    return [len(set(P).intersection((i+a,j+b) for i,j in Q)) for a,b in [(0,0),(1,0),(0,1)]]

def cap(M):
    return 16**5*M**18*(2*M-1)**11

def gap(M):
    return (32*M**10)**3 - cap(M)

def comparison(k,n):
    N = 2*n
    Gmax = max((r*(N-1-r) for r in range(2,min(k,N-1)+1)),default=0)
    def floorLog(w):
        return w.bit_length()-1
    def ceilLog(w):
        return (w-1).bit_length()
    return {'k':k,'n':n,'B2_4':1+floorLog(N**(k+N*N)),
            'recount':max(ceilLog(N**k),1+floorLog(N**(2*k+Gmax-1))//2),
            'F6':ceilLog(N**k)}

def validate(gens,M,P,Q):
    check(len(set(P))==len(set(Q))==5,'bad support')
    check(support(P,Q)==[4,4,3],'wrong overlaps')
    check(rank(gens)==5,'dependent generators')
    for g,(a,b) in zip(gens,[(1,0),(0,1),(1,1),(1,2),(1,3)]):
        # Exact polynomial identity. b=2 and b=3 stand for multiplication by s and t.
        coeff = {}
        for term,c in zip(P,g[:5]):
            coeff[term] = coeff.get(term,0)+a*c
        for (i,j),c in zip(Q,g[5:]):
            term = (i+int(b==2),j+int(b==3))
            coeff[term] = coeff.get(term,0) + int(b!=0)*c
        check(not any(coeff.values()),'wrong kernel')
    check(gap(M)>0,'nonpositive product margin')

def small_test():
    M = 2
    s,t = 64,64**4
    basis = [(s**a*t**b,0) for a,b in P]+[(0,s**a*t**b) for a,b in Q]
    def eval_pair(v):
        return tuple(sum(x*c for x,c in zip(col,v)) for col in zip(*basis))
    cube = [eval_pair(g) for g in G]
    rows = [(1,0),(0,1),(1,1),(1,s),(1,t)]
    seen = set()
    hist = [{} for _ in rows]
    for v in it.product(range(M),repeat=10):
        xa,ya = eval_pair(v)
        for bits in it.product(range(2),repeat=5):
            x = xa + M*sum(b*g[0] for b,g in zip(bits,cube))
            y = ya + M*sum(b*g[1] for b,g in zip(bits,cube))
            check((x,y) not in seen,'unexpected point collision')
            seen.add((x,y))
            for j,(c,d) in enumerate(rows):
                val = c*x+d*y
                hist[j][val] = hist[j].get(val,0)+(-1)**sum(bits)
    check(len(seen)==32*M**10,'wrong grid cardinality')
    check(all(all(v==0 for v in h.values()) for h in hist),'unbalanced projection')
    sizes = list(map(len,hist))
    check(prod(sizes)<=cap(M),'grid product bound failed')
    return {'M':M,'points':len(seen),'projected_sizes':sizes,'all_bins_balanced':True}

if __name__=='__main__':
    M = 2**16
    validate(G,M,P,Q)
    check((32*M**10)**3==2**31*M**29,'wrong power comparison')
    bad = []
    for args in [(G,2,P,Q),(G[:4]+G[:1],M,P,Q),(G[::-1],M,P,Q),(G,M,P,Q[:-1]+((3,3),))]:
        try:
            validate(*args)
        except AssertionError as e:
            bad.append(str(e))
        else:
            raise AssertionError('negative control accepted')
    print(json.dumps({'overlaps':support(P,Q),'kernel_rank':rank(G),
          'M':M,'N':32*M**10,'N_cyclic':(32*M**10)**5,
          'ell':cap(M),'gap':gap(M),'negative_controls_rejected':bad,
          'full_enumeration':small_test(),
          'bounds':[comparison(k,n) for k,n in [(2,2),(2,4),(2,8),(3,5),(8,16),(128,8)]]},
           indent=2,sort_keys=True))
