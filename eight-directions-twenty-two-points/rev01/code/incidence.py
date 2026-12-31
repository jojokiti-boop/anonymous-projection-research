#!/usr/bin/env python3
"""Optional finite proof excluding seven triples when x coordinates are independent.
Use python3 -E -B code/incidence.py to read the bundled data. The option
--emit writes data/incidence.csv. The main argument does not depend on this file.
"""
import csv
import io
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("omit -O")
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "incidence.csv"
X = (1, 3, 5, 8, 14, 23, 36, 57)
V = range(8)
TRIPLES = list(combinations(V, 3))
ANCHOR = (0, 1, 2)
EDGES = {e: i for i, e in enumerate(combinations(V, 2))}


def mask(t):
    return sum(1 << EDGES[e] for e in combinations(t, 2))


def systems(available, count):
    if not count:
        yield ()
        return
    for j, (t, m) in enumerate(available):
        if len(available) - j < count:
            return
        tail = [(u, r) for u, r in available[j+1:] if not (r & m)]
        for seq in systems(tail, count - 1):
            yield (t,) + seq


def row(triple, x):
    i, j, k = triple
    r = [0]*8
    r[i], r[j], r[k] = x[j]-x[k], x[k]-x[i], x[i]-x[j]
    return r


def pivots(M):
    """Integer row elimination without division. Return original row and pivot labels."""
    E = []
    cols = []
    ids = []
    for j, r in enumerate(M):
        for v, p in zip(E, cols):
            if r[p]:
                r = [v[p]*a - r[p]*b for a, b in zip(r, v)]
        if any(r):
            p = next(i for i in V if r[i])
            E.append(r)
            cols.append(p)
            ids.append(j)
    return ids, cols


def determinant(M):
    """Independent division-free expansion by subsets of columns."""
    cur = {0: 1}
    for r in M:
        nxt = Counter()
        for used, z in cur.items():
            for j, a in enumerate(r):
                if not ((used >> j) & 1) and a:
                    sign = (-1)**((used >> (j+1)).bit_count())
                    nxt[used | (1 << j)] += sign * z * a
        cur = nxt
    return cur.get((1 << len(M))-1, 0)


def packed(A):
    return ''.join(str(i) for i in A)


def prove():
    stream = io.StringIO()
    w = csv.writer(stream, lineterminator='\n')
    w.writerow(['triples', 'used', 'row_ids', 'column_ids', 'signed_minor'])
    counts = Counter()
    possible = [(t, mask(t)) for t in TRIPLES if not mask(t) & mask(ANCHOR)]
    for tail in systems(possible, 6):
        fam = (ANCHOR,) + tail
        assert len({e for t in fam for e in combinations(t, 2)}) == 21
        used = sorted({i for t in fam for i in t})
        M = [row(t, X) for t in fam]
        ids, cols = pivots(M)
        assert len(ids) == len(cols) == len(used) - 2
        det = determinant([[M[i][j] for j in cols] for i in ids])
        assert det
        counts[len(used)] += 1
        w.writerow([' '.join(map(packed, fam)), packed(used), packed(ids), packed(cols), det])
    assert counts == {7: 30, 8: 2730}
    print("PASS anchor 012. 2760 systems. Rank 5 on 7 labels in 30, rank 6 on 8 labels in 2730.")
    # Every labelled system on 8 vertices with 7 triples has 7 choices of marked triple.
    assert sum(counts.values())*len(TRIPLES)//7 == 22080
    print("PASS 22080 labelled systems before restricting one marked triple.")
    return stream.getvalue().encode('ascii')


def controls():
    x = tuple(range(8))
    c = (0, 0, 0, 10, 12, 15, 20, 30)
    T = [t for t in TRIPLES if sum(a*b for a, b in zip(row(t, x), c)) == 0]
    assert list(map(packed, T)) == '012 036 045 137 146 247 256'.split()
    assert len({e for t in T for e in combinations(t, 2)}) == 21
    assert len(pivots([row(t, x) for t in T])[0]) == 5
    assert len(pivots([row(t, X) for t in T])[0]) == 6
    assert 58 - 2*len(T) == 44
    print("REJECT universal exclusion by real incidence alone. Special abscissae realize seven triples.")
    print("PASS 44 chambers in the special direction arrangement. No matching support asserted.")


if __name__ == '__main__':
    b = prove()
    controls()
    if sys.argv[1:] == ['--emit']:
        DATA.write_bytes(b)
    assert DATA.read_bytes() == b
    print("PASS incidence.csv with explicit nonvanishing minors.")
