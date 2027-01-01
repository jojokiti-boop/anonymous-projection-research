"""Dense rank two. Python 3.10+, no imports from the public verifier.
Run python3 -B dense.py PATH_TO_RAW_JSON [--csv PATH] [--compare PATH].
The input is the array of rows, or a dictionary with key 'rows'.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
import csv
import io
import json


def need(ok, detail):
    if not ok:
        raise ValueError(detail)


def reduce_matrix(data, n, p):
    """Nonzero pivot rows indexed by leading column, with exact field arithmetic."""
    basis = {}
    for w in data:
        w = [v % p for v in w]
        for j in range(n):
            if w[j] == 0:
                continue
            if j not in basis:
                inv = pow(w[j], -1, p)
                basis[j] = [(inv * v) % p for v in w]
                break
            u = w[j]
            w = [(v - u * e) % p for v, e in zip(w, basis[j])]
    return basis


def check(z, d, p):
    labels = range(len(z))
    def subsets(k):
        return list(map(frozenset, combinations(labels, k)))
    cols = subsets(d)
    eq = []
    for sub in subsets(d - 1):
        for v in [[1] * len(z), z]:
            eq.append([sum(v[i] for i in f - sub) if sub <= f else 0 for f in cols])
    piv = reduce_matrix(eq, len(cols), p)
    if len(piv) + 1 != len(cols):
        return len(piv), []
    kernel = [int(i not in piv) for i in range(len(cols))]
    for i in sorted(piv, reverse=True):
        kernel[i] = -sum(v*e for v, e in zip(piv[i], kernel)) % p
    need(any(kernel) and all(sum(v*e for v, e in zip(row, kernel)) % p == 0 for row in eq),
         'null vector')
    data = dict(zip(cols, kernel))
    ranks = []
    for k in (1, 2):
        matrix = [[data.get(u | v, 0) for u in subsets(k)] for v in subsets(d - k)]
        ranks.append(len(reduce_matrix(matrix, len(matrix[0]), p)))
    return len(piv), ranks


def contractions():
    p = 1009
    need(all(p % j for j in range(2, isqrt(p)+1)), 'prime')
    for z in [list(range(9)), [2, 3, 8, 19, 27, 39, 43, 58, 87]]:
        for n, d, expected in [(6, 3, (20, [])), (8, 4, (70, [])), (9, 4, (125, [7, 15]))]:
            result = check(z[:n], d, p)
            print('nodes', z[:n], 'degree', d, 'rank and flattenings mod', p, result)
            need(result == expected, 'contraction')
    for n, d in [(6, 3), (9, 4)]:
        k = check([1] * n, d, p)[0]
        print('coincident-node control', n, d, 'rank', k)
        need(k < comb(n, d) - 1, 'coincident control')


def fits(x, caps, b):
    need(len(x) == len(caps), 'length')
    return sum(max(i-j, 0) for i, j in zip(sorted(x), caps)) <= b


def merges(x, caps, b):
    out = set()
    for i, j in combinations(range(len(x)), 2):
        y = [v for k, v in enumerate(x) if k not in (i, j)] + [x[i]+x[j]]
        if fits(y, caps, b):
            out.add((x[i], x[j]))
    return out


def cubic_cap(a):
    if a <= 5:
        return 1
    if a <= 7:
        return 2
    if a == 8:
        return 3
    return a - 1


def classify(row):
    r, R, S, a, profile, x = row
    q, e, f, t, g, b = profile
    need(r == 2 and R >= 19 and len(a) == 9 and sum(a) == S and sorted(a) == a, 'tag')
    need(x == sorted(x) and len(x) == q and 0 <= b <= 1 and q >= 7, 'bit data')
    need(R == 1 + q + e + f + t + g and S-R+b == q+2*e+3*f+4*t+5*g, 'profile')
    caps = a[:7]
    if q >= 9:
        # For a five-face x is the generator's lower bound, not a claim of exact counts.
        need(x[-5] >= 15 and 30 > caps[-1]+b and
             not fits([0, 0]+x[-5:], caps, b), 'large frequencies')
        return 'D-heavy'
    if q == 8:
        need(g == 0 and x[0] > b, 'auxiliary allowed')
        m = merges(x, caps, b)
        if not m:
            return 'D-merge'
        need(m <= {(1, 4), (4, 4)}, 'uncovered merge')
        if (4, 4) in m:
            need((R, S, tuple(profile), tuple(x)) in {
                (24, 69, (8, 9, 5, 1, 0, 0), (1, 4, 4, 4, 8, 8, 8, 8)),
                (37, 119, (8, 13, 11, 4, 0, 1), (4, 4, 4, 14, 14, 14, 14, 15))},
                 'shared incidence')
        if (1, 4) in m:
            need((R, S, tuple(profile), tuple(x)) ==
                 (24, 69, (8, 9, 5, 1, 0, 0), (1, 4, 4, 4, 8, 8, 8, 8)),
                 'square merger')
            return 'D-triangle+quartic' if (4, 4) in m else 'D-square-quartic'
        return 'D-triangle'
    need(g == 0, 'five-face')
    if t:
        need(e < 15 and (t >= 2 or f < 7), 'quartic aperture')
        return 'D-quartic'
    need(b == 0 and 3 <= f <= 5, 'cubic profile')
    if f == 5:
        need(max(cubic_cap(i) for i in a[:7]) <= 3 and
             sum(cubic_cap(i) for i in a[:7]) < 3*f, 'axis count')
        return 'D-axes'
    need((f == 3 and max(a) <= 7) or (f == 4 and a[7] <= 7 and a[8] <= 8),
         'plane row hypotheses')
    need(6+max(cubic_cap(i) for i in a) < 3*f, 'row of dimension two')
    return 'D-plane'


def nine(rows):
    parts = {2: [], 3: [], 4: []}
    for q, lower in [(2, 16), (3, 12), (4, 8)]:
        costs = [i for i in range(lower, 39) if i == 8 or i == 12 or i >= 14]
        parts[q] = [a for a in combinations_with_replacement(costs, q) if sum(a) == 38]
    need(parts == {2: [(16, 22), (17, 21), (18, 20), (19, 19)],
                   3: [(12, 12, 14)], 4: [(8, 8, 8, 14)]}, 'R9 layer costs')
    print('R9 layer arithmetic', parts)
    slices = [x for x in combinations_with_replacement([4, 6, 7, 8], 5) if sum(x) <= 22]
    need(slices == [(4,)*5, (4,)*4+(6,)], 'five values')
    print('R9 five slices', slices)
    tags = set()
    for r, R, S, a, p, x in rows:
        if R != 9:
            continue
        tags.add((r, S, tuple(a)))
        need(17 <= S <= 19, 'R9 sum')
        if S == 19:
            need(r == 3 and p == [6, 2, 0, 0, 0, 0], 'R9 sum 19')
    print('R9 tags by S', sorted(Counter(S for r, S, a in tags).items()))
    need(Counter(S for r, S, a in tags) == {17: 6, 18: 18, 19: 12}, 'R9 tags')


def main():
    parser = ArgumentParser()
    parser.add_argument('raw')
    parser.add_argument('--csv')
    parser.add_argument('--compare')
    args = parser.parse_args()
    data = json.loads(Path(args.raw).read_text())
    rows = data['rows'] if isinstance(data, dict) else data
    need(rows == sorted(rows) and len(rows) == len(set(map(str, rows))) == 1441, 'input rows')
    contractions()
    nine(rows)
    out = io.StringIO(newline='')
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['raw0','r','R','S','a','rule'])
    counts = Counter()
    for i, row in enumerate(rows):
        r, R, S, a, p, x = row
        if r == 2 and R >= 19:
            name = classify(row)
            w.writerow([i, r, R, S, ' '.join(map(str, a)), name])
            counts[name] += 1
    print('dense', sum(counts.values()), sorted(counts.items()))
    need(counts == {"D-axes": 8, "D-heavy": 68, "D-merge": 34, "D-plane": 9, "D-quartic": 46, "D-square-quartic": 2, "D-triangle": 1, "D-triangle+quartic": 1}, "rule counts")
    need(not fits([8]*6+[16], [10]*7, 1) and fits([8]*6+[16], [10]*7, 6),
         'cap control')
    x = [1, 4, 4, 4, 8, 8, 8, 8]
    need(merges(x, [6, 7, 8, 8, 8, 8, 8], 0) == {(1, 4), (4, 4)}, 'two readings')
    bad = [2, 33, 103, [9, 10]+[12]*7, [7, 14, 9, 2, 0, 2], [6, 6, 11, 11, 12, 12, 12]]
    try:
        classify(bad)
    except ValueError:
        print('inadmissible slack rejected, cap and two-reading controls passed')
    else:
        raise ValueError('corrupt control escaped')
    result = out.getvalue().encode('ascii')
    if args.csv:
        Path(args.csv).write_bytes(result)
    if args.compare:
        need(Path(args.compare).read_bytes() == result, 'ledger mismatch')
    print('PASS. These are finite checks. The exclusions require the ordinary proofs.')


if __name__ == '__main__':
    main()
