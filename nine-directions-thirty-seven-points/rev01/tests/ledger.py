"""Render the arithmetic ledger from the supplied certificates, then compare all bytes."""
from collections import Counter, defaultdict
from pathlib import Path
from hashlib import sha256
import argparse, csv, io, json

C = Path(__file__).resolve().parents[1] / "certificates"
BHEAD = ("raw0", "r", "R", "S", "a", "binary", "frequencies", "orders", "rule", "disposition")
KEY = ("r", "R", "S", "a")
def need(condition, message):
    if not condition:
        raise ValueError(message)

def data(name):
    return json.loads((C / (name + ".json")).read_text("utf-8"))

def spaced(xs):
    return " ".join(map(str, xs or []))

def render(header, items):
    f = io.StringIO(newline="")
    w = csv.writer(f, lineterminator="\r\n")
    w.writerow(header)
    w.writerows(items)
    return f.getvalue().encode("ascii")

def rejected(name, fn, *args):
    try:
        fn(*args)
    except ValueError as e:
        print("negative control rejected", name, "-", e)
    else:
        raise RuntimeError("control escaped " + name)

def check_branches(n, rows, rules):
    expected = 533 if n == 37 else 219
    need(len(rows) == expected and rows == sorted(rows), "raw order or count")
    counts = Counter(v[0] for v in rules)
    extra = [397,405,426] if n == 37 else []
    need(counts == Counter(range(expected)) + Counter(extra), "wrong branch coverage by index")
    for i in extra:
        split = [v for v in rules if v[0] == i]
        need({v[2] for v in split} == {"repeated quadratic factor","skew"},
             "one split alternative omitted or duplicated")
        need({tuple(v[1][-2:]) for v in split} == {(1,1),(2,2)}, "wrong merger alternatives")
    need(len(set((v[0], tuple(v[1] or ())) for v in rules)) == len(rules), "duplicated options")

def endpoint_action(tag):
    r,R,S,z = tag
    if R == 12: return "scalar12"
    if R == 8: return "pencil" if S == 16 else "lines"
    if S == 19: return "contraction"
    if z.count("1") >= 3: return "lines"
    if R >= 10: return "scalar"
    if z == "112222224": return "Gram"
    need(z in ["112222233","122222223","222222222"], "unlisted 36 case")
    return "sixth"

def check_load(z, others, load, case):
    need(z.count("1") == 1 and len(z) == 9, "requires exactly one line")
    p = z.count("2")
    need(p in (7,8) and others == p-2, "wrong count of other planes")
    need(load == 1+4+others, "wrong load lower bound")
    need((load,case) in [(11,"overload"),(10,"equality")], "wrong capacity comparison")

def tables():
    out = {}
    route_data = data("routing")
    routes = {tuple(v[:4]):v[4] for v in route_data["routes"]}
    need(len(routes) == len(route_data["routes"]) == 52, "route key collision")
    need(Counter(routes.values()) == dict(lines=16,pencil=7,contraction=12,fifth=7,sixth=10),
         "route counts")
    for n in (36,37):
        rows = data("rows"+str(n))["rows"]
        decisions = data("decisions"+str(n))
        rules = decisions["rules"]
        check_branches(n,rows,rules)
        pre, post = defaultdict(list), defaultdict(list)
        branches = []
        for item in rules:
            j,opt,rule = item[:3]
            r,R,S,a,binary,freq = rows[j]
            z = "".join(map(str,a))
            need(len(z)==9 and a==sorted(a) and S==sum(a), "rank word")
            key = (r,R,S,z)
            dest = rule
            if rule in ("low","moment"):
                pre[key].append(j)
                if rule=="moment" and item[3][1]:
                    dest = "scalar"
                else:
                    post[key].append(j)
                    dest = routes[key] if n==37 else endpoint_action(key)
            branches.append((j,*key,spaced(binary),spaced(freq),spaced(opt),rule,dest))
        need(sorted(pre)==list(map(tuple,decisions["including_moment"])), "pre-scalar tags")
        need(sorted(post)==list(map(tuple,decisions["remaining"])), "post-scalar tags")
        indices = sorted(j for group in post.values() for j in group)
        need(len(set(indices)) == len(indices), "multiple surviving options for same index")
        print(n, "raw",len(rows),"branches",len(branches),
              "surviving indices",len(indices),"surviving tags",len(post))
        print(n,"branch dispositions",sorted(Counter(x[-1] for x in branches).items()))
        if n == 36:
            need((len(pre),len(indices),len(post))==(40,47,33), "36 counts")
            out["branches36.csv"] = render(BHEAD,branches)
            stages = [[],[],[]]
            endpoint_rows = []
            for k in sorted(pre):
                d = endpoint_action(k)
                need((d in ("scalar","scalar12")) == (k not in post),"36 scalar route")
                flags = [int(d in s) for s in ({"scalar","Gram","sixth"},{"Gram","sixth"},{"sixth"})]
                for flag,stage in zip(flags,stages):
                    if flag: stage.append(list(k))
                endpoint_rows.append((*k,d,*flags,spaced(pre[k])))
            need(stages == route_data["endpoint"] and list(map(len,stages))==[14,8,6],"36 stages")
            print("36 pre-scalar tags",len(pre),"selected, after scalar, after Gram",list(map(len,stages)))
            out["endpoint36.csv"] = render((*KEY,"route","in14","in8","in6","raw0"),endpoint_rows)
            continue
        need(len(indices) == 91 and set(post) == set(routes), "37 survivors")
        need(len(branches)-len(indices) == 445, "37 exclusions")
        out["branches536.csv"] = render(BHEAD,branches)
        out["routes52.csv"] = render((*KEY,"route","raw0"),
            [(*k,routes[k],spaced(post[k])) for k in sorted(routes)])
        loads = []
        ids = defaultdict(list)
        for k in sorted(routes):
            z = k[-1]
            if routes[k]!="sixth" or z.count("1")!=1: continue
            p = z.count("2")
            others = p - 2
            load = 1 + 4 + others
            outcome = "overload" if load>10 else "equality"
            check_load(z,others,load,outcome)
            ids[p] += post[k]
            loads.append((*k,p,others,load,10,outcome,spaced(post[k])))
        need(ids=={8:[5,6,104,105,106,107],7:[12,123,124,125]}, "one-line sixth tags")
        print("37 one-line sixth, plane count to raw IDs",dict(ids))
        out["load37.csv"] = render((*KEY,"planes","others","load_min","capacity","case","raw0"),loads)
        corrupted = rules[:]
        i,j = (h for h,v in enumerate(rules) if v[0]==397)
        corrupted[i] = corrupted[j]
        rejected("duplicate at 397 with unchanged totals",check_branches,n,rows,corrupted)
        rejected("lost index at 37",check_branches,n,rows,rules[1:])
        rejected("five others for eight planes",check_load,"122222222",5,10,"equality")
        rejected("overload for seven planes",check_load,"122222223",5,10,"overload")
    return out

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true",help="regenerate the five local CSVs")
    args = p.parse_args()
    files = tables()
    for name,b in files.items():
        path = C / name
        if args.write: path.write_bytes(b)
        need(path.read_bytes()==b,"CSV mismatch "+name)
        print(sha256(b).hexdigest(),name,"rows",len(b.splitlines())-1)
    print("PASS. Counts and conditional loads alone do not prove geometric exclusion.")
if __name__=="__main__":
    main()
