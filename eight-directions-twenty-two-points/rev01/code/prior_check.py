#!/usr/bin/env python3
"""Exact, offline controls for the literature comparison. Python 3.10+, standard library.
Every positive is an example for its specified rows only. No routine proves
generic separation or a universal collision by sampling.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod


def check(test, msg):
    if not test:
        raise AssertionError(msg)


def profile(sites, row):
    a, b = row
    return Counter(a*x+b*y for x, y in sites)


def validate(x, y, rows, n):
    check(len(x) == len(y) == n and Counter(x) != Counter(y), "input")
    check(all(profile(x, d) == profile(y, d) for d in rows), "histograms")


def lattice():
    # V. Ghiglione (2019), p. 55, Table 3.1, m=8 (credits M. Kiermaier).
    # https://d-nb.info/118325928X/34
    # Rows are normals to the eight listed X-ray directions.
    rays = [(1,0), (0,1), (1,1), (1,-1), (2,1), (1,2), (2,-1), (3,1)]
    rows = [(-b, a) for a, b in rays]
    check(all(a*d != b*c for (a,b),(c,d) in combinations(rows, 2)), "parallel")
    # Signed cube sum via all 256 subsets. Coefficients of the Laurent product.
    mass = Counter()
    for k in range(9):
        for S in combinations(rays, k):
            p = (sum(a for a, b in S), sum(b for a, b in S))
            mass[p] += (-1)**k
    x = list((+mass).elements())
    y = list((-mass).elements())
    check(len(set(x+y)) == 24, "unit coefficients")
    validate(x, y, rows, 12)
    extra = [(100+j, j*j) for j in range(7)]
    validate(x+extra, y+extra, rows, 19)
    repeated = [(100,100)]*7
    validate(x+repeated, y+repeated, rows, 19)
    validate(x+extra+[(107,49)], y+extra+[(107,49)], rows, 20)
    validate(x+repeated+[(100,100)], y+repeated+[(100,100)], rows, 20)
    validate(x+extra+[(107,49),(108,64)],y+extra+[(107,49),(108,64)],rows,21)
    validate(x+repeated+[(100,100)]*2,y+repeated+[(100,100)]*2,rows,21)
    tail=[(107,49),(108,64),(109,81)]
    validate(x+extra+tail,y+extra+tail,rows,22)
    validate(x+repeated+[(100,100)]*3,y+repeated+[(100,100)]*3,rows,22)
    check(profile(x+extra, (1,20)) != profile(y+extra, (1,20)), "changed row")
    print("Ghiglione Table 3.1: 12+12 disjoint, total mass 24, 8 rows."
          " Fresh and repeated padding to 19, 20, 21 and 22 pass. Changed row fails.")


def polygon():
    # Alpers-Larman v3, section 1, https://arxiv.org/pdf/1406.0781v3
    # At 2n vertices the folded cos index is modulo 4n.
    for n in (19,20,21,22):
        def spectrum(parity, r):
            return sorted(min((2*j-r)%(4*n), (r-2*j)%(4*n)) for j in range(parity,2*n,2))
        check([r for r in range(2*n) if spectrum(0,r) == spectrum(1,r)]
              == list(range(1,2*n,2)), "regular polygon")
        print(f"Regular {2*n}-gon: disjoint {n}+{n}, odd rows r=1,3,...,15 pass."
              f" Every even r in [0,{2*n}) fails.")


def fano():
    # K. Tanzawa, Rev12, sections 1-2. https://doi.org/10.5281/zenodo.25822571
    # Enumerate all relabellings independently. Here only a sample of slopes is tested.
    index = range(7)
    lines = [L for L in combinations(index,3) if (L[0]+1)^(L[1]+1)^(L[2]+1) == 0]
    signs, counts = {}, Counter()
    for p in permutations(index):
        key = tuple(sorted(tuple(sorted(p[i] for i in L)) for L in lines))
        sign = (-1)**sum(p[i]>p[j] for i,j in combinations(index,2))
        check(signs.setdefault(key,sign) == sign, "parity")
        counts[key] += 1
    check(Counter(signs.values()) == {-1:15,1:15} and set(counts.values()) == {168}, "orbit")
    s = (-4,-2,0,1,6,9,11)
    def site(F):
        return (sum(prod(s[i] for i in index if i not in L) for L in F),
                sum(prod(s[i] for i in L) for L in F))
    x, y = ([site(F) for F, sign in signs.items() if sign == t] for t in (1,-1))
    check(len(set(x)) == len(set(y)) == 15, "same-sign repeats")
    rows = [(1,u) for u in s]
    validate(x,y,rows,15)
    delta = sum(b**7 for a,b in x) - sum(b**7 for a,b in y)
    check(abs(delta) == 105*prod(v-u for u,v in combinations(s,2)), "Vandermonde")
    check(profile(x,(0,1)) != profile(y,(0,1)), "vertical row")
    pad = [(10**7,i) for i in range(4)]
    check(len(set(x+pad)) == len(set(y+pad)) == 19, "padding")
    validate(x+pad,y+pad,rows,19)
    pad.append((10**7,4))
    check(len(set(x+pad)) == len(set(y+pad)) == 20, "padding to twenty")
    validate(x+pad,y+pad,rows,20)
    pad.append((10**7,5))
    check(len(set(x+pad)) == len(set(y+pad)) == 21, "padding 21")
    validate(x+pad,y+pad,rows,21)
    pad.append((10**7,6))
    check(len(set(x+pad)) == len(set(y+pad)) == 22, "padding 22")
    validate(x+pad,y+pad,rows,22)
    print("Rev12 sample: 5040 relabellings, 30 planes, 15 per sign."
          " Seventh moment factor 105, 7 rows pass at 15, 19, 20, 21 and 22. Vertical fails.")


def ln_bounds(x):
    # ln x = 2 atanh z, z=(x-1)/(x+1), nonnegative geometric majorant on tail.
    z = (x-1)/(x+1)
    check(0 <= z < 1, "atanh domain")
    n = 18
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def balanced(n):
    # C. G. Lester and R. H. Sorensen, https://arxiv.org/pdf/2611.06470v4
    # Theorem 1.1 (1c), k=2. This is a sufficient count, not a minimum for the problem.
    l2,u2 = ln_bounds(Q(2))
    l,u = ln_bounds(Q(2*n,32))
    l,u = 5*l2+l, 5*u2+u
    def products(m, L, denom):
        seq = [L/denom]
        for j in range((m+1)//2):
            factor = 1-Q(m,4*(m-j))/L
            check(factor>0,"factor")
            seq.append(seq[-1]*factor)
        return seq
    for m in range(2,60):
        lo, hi = products(m,l,u2), products(m,u,l2)
        winners = []
        for q in range(2,m+1):
            t,r = divmod(m,q)
            def B(a):
                return (q-r)*a[t]+(r*a[t+1] if r else 0)
            if B(hi) < q-1:
                winners.append(q)
            else:
                check(B(lo) >= q-1, "strict test unresolved")
        if winners:
            return m, winners
    raise AssertionError("bound not reached")


if __name__ == "__main__":
    lattice()
    polygon()
    fano()
    for n,m in [(18,47),(19,48),(20,49),(21,50),(22,51)]:
        check(balanced(n) == (m,[2]),"Lester-Sorensen")
        print(f"Lester-Sorensen v4 (1c) at k=2,n={n}: first m={m}, q=2.")
