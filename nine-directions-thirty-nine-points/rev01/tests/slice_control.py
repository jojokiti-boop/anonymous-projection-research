"""Local checks of the pairwise obstruction. No planar realization is assumed."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rectangle_test():
    # Common rows and columns come first in each of two 3-by-3 supports.
    # No sign, cubic or third-slice condition enters this overcount.
    counts = Counter()
    perms = list(permutations(range(3)))
    for m, n, p, q in product(range(1, 4), range(1, 4), perms, perms):
        a, b = ({(i, r[i]) for i in range(m) if r[i] < n} for r in (p, q))
        h = m*n - len(a | b)
        if a.isdisjoint(b):
            check(h <= (m-2)*(n-2)+2, "parallel distinct maps")
        if h == 3:
            counts[m, n, len(a & b)] += 1
            # Same missing map identifies common rows and common columns.
            check(not (m == n == len(a & b)), "coincident maps")
            # Parallel distinct maps cannot both take a given triple onto
            # the same triple: summing the three image labels fixes the shift.
            check(a & b or m == n == 3, "distinct parallel candidate")
    check(counts == {(2, 2, 1): 4, (2, 3, 1): 12, (3, 2, 1): 12,
                     (3, 3, 0): 12}, "support table")
    print("Unsigned ordered masks (m,n,shared missing) at overlap 3:", sorted(counts.items()))


def inspect(w):
    B, C = ({k[i] for k in w} for i in range(2))
    check(len(w) == 6 and len(B) == len(C) == 3 and set(w.values()) == {-1, 1}, "unit")
    for i, values in enumerate((B, C)):
        for z in values:
            check(sum(v for k, v in w.items() if k[i] == z) == 0, "balance")
    missing = sorted(set(product(B, C)) - set(w))
    (b, c), (d, e), _ = missing
    v = F(e-c, d-b)
    u = c-v*b
    check(v and all(y == u+v*x for x, y in missing), "affine missing graph")
    a, r, s = (sum(t*x**i*y**j for (x, y), t in w.items())
               for i, j in ((1, 1), (2, 1), (1, 2)))
    x, y, z = sorted(B)
    check(a == 0 and s == -v*r and abs(r) == abs(v*(x-y)*(y-z)*(z-x)), "cubics")
    return u, v, r, s


def examples():
    # The det-48 layer, specified by the two lists of positive/negative pairs.
    p = {(0, 2): 1, (1, 0): 1, (2, 4): 1, (0, 0): -1, (1, 4): -1, (2, 2): -1}
    q = {(0, 0): 1, (1, 4): 1, (4, 3): 1, (0, 3): -1, (1, 0): -1, (4, 4): -1}
    r = {k: -p.get(k, 0)-q.get(k, 0) for k in p.keys() ^ q.keys()}
    w = [p, q, r]
    check(all(sum(a.get(k, 0) for a in w) == 0 for k in set(p) | set(q)), "pointwise")
    check(all(len(a.keys() & b.keys()) == 3 for a, b in permutations(w, 2)), "overlap")
    rows = [inspect(a) for a in w]
    check(rows == [(4, -2, 4, 8), (4, -1, -12, -12), (4, -F(1, 2), 8, 4)], "maps")
    for a, b in permutations(rows, 2):
        det = a[2]*b[3]-a[3]*b[2]
        check(abs(det) == 48 and det == a[2]*b[2]*(a[1]-b[1]), "determinant")
    print("Common intercept 4, slopes -2, -1, -1/2, every pair has |det| = 48")
    # A sharp parallel pair has only two shared occupied sites.
    t = {(x, y+2): s for (x, y), s in p.items()}
    check(inspect(t) == (6, -2, 4, 8) and len(p.keys() & t.keys()) == 2, "sharpness")
    print("Parallel distinct missing maps can attain overlap 2. PASS local controls")


if __name__ == "__main__":
    rectangle_test()
    examples()
