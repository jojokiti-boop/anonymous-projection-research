"""Exact checks for Section 11, with no computer algebra dependency.

The signed arrays model one layer with three block coordinates A, B, C.
No realization by a common planar configuration or nine matchings is assumed.
The examples test exceptional layers. Identities use bounded-degree interpolation.
"""
from itertools import combinations, product


def require(test, reason):
    if not test:
        raise ValueError(reason)


def patterns():
    # Search ternary 3 by 3 matrices directly, then insert a zero row and column.
    labels = tuple(combinations(range(4), 3))
    for v in product((-1, 0, 1), repeat=9):
        if any(sum(v[3*i:3*i+3]) or sum(v[i::3]) or not any(v[i::3])
               or not any(v[3*i:3*i+3]) for i in range(3)):
            continue
        for rows, cols in product(labels, repeat=2):
            w = [0]*16
            for (i, j), a in zip(product(rows, cols), v):
                w[4*i+j] = a
            yield tuple(w)


def matrix(s):
    return tuple("0+-".index(c) if c != "-" else -1 for c in s if c != "/")


def third(a, b):
    return tuple(-u-v for u, v in zip(a, b))


def mixed(w, B, C, p=1, q=1):
    return sum(v*B[k//4]**p*C[k%4]**q for k, v in enumerate(w))


def determinant(M):
    (a, b), (c, d) = M
    return a*d-b*c


a = matrix("+-00/0+-0/-0+0/0000")
b3 = matrix("0+-0/-0+0/+-00/0000")
b4 = matrix("0+0-/0-+0/0000/00-+")


def census():
    candidates = set(patterns())
    options = {w for w in candidates if third(a, w) in candidates}
    require(len(candidates) == 192 and a in candidates and len(options) == 8,
            "cycle or pair count")
    seen = set()
    for b, size in [(b3, 2), (b4, 6)]:
        orbit = set()
        for j in range(3):
            order = [(i+j) % 3 for i in range(3)] + [3]
            for w in (b, third(a, b)):
                orbit.add(tuple(w[4*i+k] for i, k in product(order, repeat=2)))
        require(len(orbit) == size and orbit.isdisjoint(seen), "orbit")
        seen.update(orbit)
    require(seen == options, "orbit cover")
    print("192 signed cycles, 8 partners, disjoint orbits 2 and 6")


def identities():
    # Multilinear before solving for r,t. In the first orbit r=x would
    # force x^2-x+1=0, which has negative discriminant.
    for x, y, r, t in product(range(2), repeat=4):
        B, C = (0, 1, x, y), (0, 1, r, t)
        require([mixed(w, B, C) for w in (a, b3, b4)] ==
                [1+(x-1)*r, r-x, -1+r+y*(t-r)], "quadratic identities")
    # In the second orbit multiply C by d=y(1-x) before evaluating.
    # Every coordinate has degree <=1 separately in x and y. Each cubic
    # contributes degree <=3 and the determinant <=6 per variable.
    for x, y in product(range(7), repeat=2):
        d = y*(1-x)
        B, C = (0, 1, x, y), (0, d, y, y-x)
        require(all(mixed(w, B, C) == 0 for w in (a, b4)), "elimination")
        M = [[mixed(w, B, C, p, 3-p) for p in (2, 1)] for w in (a, b4)]
        require(determinant(M) == x*x*(x-y)*(y-1)*y*y*(1-x),
                "cleared determinant")
        # This separate identity has degree <=2 in each argument.
        require(determinant(((x*x-x, x*y), (x*y, y*y-y))) ==
                x*y*(1-x-y), "four A values")
    print("Both orbit identities and the four-value determinant verified")


def layer(A, W, B, C, mass):
    require(len(A) == len(W) == len(set(A)), "A labels")
    require(len(set(B)) == len(set(C)) == 4, "B and C labels")
    require(sum(max(v, 0) for w in W for v in w) == mass and
            sum(max(-v, 0) for w in W for v in w) == mass, "mass")
    require(all(sum(col) == 0 for col in zip(*W)), "A fibres")
    require(all(sum(w[4*i:4*i+4]) == sum(w[i::4]) == 0
                for i in range(4) for w in W), "B,C fibres")

    def moment(j, k, p, q):
        return sum(x**j*y**k*mixed(w, B, C, p, q) for (x, y), w in zip(A, W))

    require(all(moment(*e) == 0 for e in product(range(4), repeat=4)
                if sum(e) <= 3), "low moment")
    return [[moment(j, 1-j, p, 3-p) for p in (2, 1)] for j in (1, 0)]


def controls():
    B, C = (0, 1, 2, 4), (2, 0, 4, 3)
    A, W = ((1, 0), (0, 1), (0, 0)), (a, b4, third(a, b4))
    Q = layer(A, W, B, C, 9)
    require(Q == [[4, 8], [-12, -12]] and determinant(Q) == 48, "mass nine")
    print("Balanced mass 9 with zero moments through 3,", Q, "det 48")
    aligned = layer(((1, 2), (0, 0)), (a, tuple(-v for v in a)), B, C, 6)
    require(aligned == [[4, 8], [8, 16]] and determinant(aligned) == 0,
            "aligned mass six")
    print("Aligned mass 6,", aligned, "det 0")
    try:
        layer(A, W, B, (2, 0, 4, 5), 9)
    except ValueError as error:
        require(str(error) == "low moment", "unexpected failure")
    else:
        raise RuntimeError("corrupted cubic accepted")
    print("Rejected altered C coordinate despite unchanged fibre balances")


if __name__ == "__main__":
    census()
    identities()
    controls()
    print("PASS local checks only")
