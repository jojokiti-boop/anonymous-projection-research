"""Exact mass-38 checks. Invoke using python3 -B check.py ind.json output-directory."""
import csv, hashlib, itertools, json, sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path


def need(x, reason):
    if not x:
        raise ValueError(reason)


def load(u):
    return u + sum(j.bit_count() for j in range(u))


@cache
def cost(k):
    if k <= 0:
        return 0
    return min(c + cost(k - h) for h, c in enumerate([4, 5, 8, 9], 1))


@cache
def possible(k, limit):
    if k == 0:
        return limit >= 0
    if cost(k) > limit:
        return False
    for c in range(5, limit + 1):
        u = c-k-1
        if u > 0 and (7 if u == 4 else load(u)) >= c:
            return True
    return False


def skew(l, rho):
    if l == 6:
        return rho[0] >= 3
    if l == 5:
        return rho[0] >= 2 and rho[4] >= 3
    if l == 4:
        return rho[0] >= 1 and rho[1] >= 2 and rho[8] >= 3 and (rho[0] >= 2 or rho[5] >= 3)
    if l == 3:
        return (rho[0] > 0 or rho[1] >= 2) and (rho[2] >= 2 or rho[5] >= 3)
    if l == 2:
        return rho[1] >= 1
    return True


def valid_pairing(a, rho, k):
    def visit(j, available, sigma):
        if not available:
            u = sorted(sigma)
            return u[0]+u[1]+u[4]+u[5] >= k
        for x in sorted(set(available)):
            if int(a[j] >= 2) <= x < a[j]:
                rest = available.copy()
                rest.remove(x)
                if visit(j+1, rest, sigma+[a[j]-1-x]):
                    return True
        return False
    return visit(0, list(rho), [])


@cache
def stress(R, a, bound, kernel=True, restore=True):
    S = sum(a)
    d = S-2*R+1
    need(d >= 1, "nonpositive stress lower bound")
    def candidates(v, lim):
        j = len(v)
        if j == 9:
            if sum(v[:3]+v[4:7]) >= bound:
                yield v
            return
        for h in range(max(int(a[j] >= 2), v[-1] if j else 0), a[j]):
            if h*(9-j) > lim:
                break
            yield from candidates(v+(h,), lim-h)

    def allows(k, s):
        return possible(k, s) if kernel else s >= max(cost(k), 5 if k else 0)
    unmatched = 0
    for l in range(min(6, d)+1):
        k = d-l
        if k and sum(x >= 3 for x in a) < 5:
            continue
        if not allows(k, S-9-(3*bound+1)//2):
            continue
        for rho in candidates((), S-9-cost(k)):
            if not skew(l, rho) or not allows(k, S-9-sum(rho)):
                continue
            if restore and not valid_pairing(a, rho, k):
                unmatched += 1
                continue
            return "open", (l, k, rho)
    return ("pairing" if unmatched else "stress"), unmatched


@cache
def scalar(R, S):
    T = 9*R-2*S
    c = F(T, 261)
    E = R-T*c
    U = (R-29*c)*(R+9*c)/38-E
    D = U**2-38*E*c**2
    return U, D, U > 0 and D > 0


def merges(q, p, x, cap, slack):
    if q == p:
        if sum(max(i-j, 0) for i, j in zip(sorted(x), cap)) <= slack:
            yield ()
        return
    for i, u in enumerate(x):
        tail = x[:i]+x[i+1:]
        if u <= slack:
            for r in merges(q-1, p, tail, cap, slack-u):
                yield ((u, 0),)+r
        for j, v in enumerate(tail):
            if u <= v:
                y = tail[:j]+(u+v,)+tail[j+1:]
                for r in merges(q-1, p, y, cap, slack):
                    yield ((u, v),)+r


def branches(row):
    r, R, S, a, (q, e, f, t, g, b), x = row
    if 1+9-r+5 >= R and scalar(R, S)[2]:
        yield "fourth5" if R == 15-r else "fourth4", (), ""
        return
    if (R, S) == (10, 21):
        yield "fifth", (), ""
        return
    if r == 2:
        need(R in (12, 13) and q == 7 and f == 1 and t == g == b == 0, "rank-two case")
        if sum(z >= 4 for z in a) < 7:
            yield "cubic-support", (), ""
        else:
            need(sum(z > 4 for z in a) <= 1 and e > 3, "bipartite guard")
            yield "cubic-partition", (), ""
        return
    need(r == 3 and g == 0, "stress invocation")
    cap = a[:3]+a[4:7]
    options = set()
    for m in set(merges(q, 6, x, cap, b)):
        if not m:
            options.add(("ordinary", e, f, t, b))
            continue
        need(len(m) == 1, "more than one extra bit after cap test")
        (u, v), = m
        if v == 0:
            need(u == b == 1, "auxiliary terms")
            options.add(("auxiliary", e, f, t, b-1))
        elif u == 1:
            options.add(("square", e+1, f, t, b+1))
        else:
            need(u == 2 and b == 0, "higher repetition")
            options.add(("repeated", e, f+1, t, 2))
    if not options:
        yield "no-merge", (), ""
        return
    for op in sorted(options):
        typ, E, H, J, B = op
        need(6+2*E+3*H+4*J-(S-R) == B, "ordinary budget")
        rule, data = stress(R, a, 2*E-B)
        need(rule != "open", f"unresolved {row} {op} {data}")
        yield rule, op, data


def check_rows(rows):
    need(len(rows) == 1441 and rows == sorted(rows), "count/order")
    compact = json.dumps(rows, separators=(',', ':')).encode()
    digest = hashlib.sha256(compact).hexdigest()
    need(digest == "4e043780ad3abcf953599d90abca0c0515d38a08770f305c82a4e48ad24ee8f3", "raw digest")
    return digest


def control():
    need(not possible(2, 5) and not possible(3, 8) and not possible(4, 9), "kernel load")
    need(possible(3, 9) and possible(4, 10) and cost(5) == 13, "relaxed kernel")
    a = tuple(map(int, "233334444"))
    need(stress(13, a, 8, False, False)[0] == "open" and stress(13, a, 8)[0] == "stress", "load controls")
    a = tuple(map(int, "124444444"))
    need(stress(13, a, 6, True, False)[0] == "open" and stress(13, a, 6)[0] == "pairing", "pairing controls")
    need(scalar(13,30)[2] and not scalar(13,31)[2], "scalar controls")
    need(all(17+2*d > load(5+d) for d in range(6)), "fourth pencil")
    print("PASS kernel / relaxed kernel / load / pairing / scalar / fourth-pencil controls")


def main():
    rows = json.loads(Path(sys.argv[1]).read_bytes())
    if isinstance(rows, dict):
        rows = rows["rows"]
    base = Path(sys.argv[2])
    base.mkdir(exist_ok=True, parents=True)
    print("raw digest", check_rows(rows))
    for name, bad in [("delete", rows[:-1]), ("replace", rows[:-1]+rows[-2:-1])]:
        try:
            check_rows(bad)
        except ValueError as ex:
            print("control rejected", name, ex)
        else:
            raise RuntimeError("corruption accepted")
    control()
    out, branch, points, tags = [], [], set(), set()
    for i, (r,R,S,a,p,x) in enumerate(rows):
        if not ((r == 3 and R >= 10) or (r == 2 and R in (12,13))):
            continue
        a = tuple(a)
        key = (i,r,R,S," ".join(map(str,a)))
        tags.add(key[1:])
        rules = set()
        for rule, op, data in branches((r,R,S,a,tuple(p),tuple(x))):
            branch.append((*key, rule, " ".join(map(str,op)), data))
            rules.add(rule)
            if rule.startswith("fourth"):
                points.add((R,S))
        need(rules, "missing rule")
        final = "pairing" if rules == {"stress", "pairing"} else "+".join(sorted(rules))
        out.append((*key, final))
    head = ["raw0","r","R","S","a","rule"]
    for name, data, hdr in [("high.csv",out,head),("branches.csv",branch,head+["option_e_f_t_b","pairings_rejected"])]:
        with (base/name).open("w", encoding="ascii", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(hdr)
            w.writerows(data)
        print(name,len(data),sorted(Counter(z[5] for z in data).items()))
    print("distinct tags",len(tags))
    for R,S in sorted(points):
        print("scalar",R,S,*scalar(R,S))
    print("PASS",len(out),"covered raw indices")

if __name__ == "__main__":
    main()
