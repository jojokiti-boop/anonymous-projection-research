"""Offline S4 audit. Pass the D39 working tree, or run this file in tests/.
No imports from any proof generator. All raw indices in the output are zero-based.
"""
import csv
import hashlib
import io
import itertools as it
import json
from collections import Counter
from pathlib import Path
import sys
import zipfile

if not __debug__:
    raise SystemExit("Enable assertions")
root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
fixed = {
    38: "b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45",
    37: "072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a"
}

def archive(n, blob):
    assert hashlib.sha256(blob).hexdigest() == fixed[n]
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        assert z.testzip() is None
        pref = f"D{n}_Rev01_Release/"
        assert len(set(z.namelist())) == len(z.namelist())
        assert all(p.startswith(pref) for p in z.namelist())
        return {p[len(pref):]:z.read(p) for p in z.namelist()}

def readcsv(blob):
    return list(csv.DictReader(io.StringIO(blob.decode("utf-8-sig"))))

b = archive(38,(root/"reference/D38_Rev01_Release.zip").read_bytes())
a = archive(37,b["reference/D37_Rev01_Release.zip"])
prefix = "inherited/core06/plane/"
s = prefix+"stress/"
bounds = json.loads(a[prefix+"plane.json"])
costs = [(10-k)*bounds[str(k)]["by_rank"]["2"][3] for k in (6,7,8)]
assert costs == [36,42,42] and bounds["9"]["by_rank"]["4"][3] == 45
print("P11 layer costs at 34", costs, "rank >=4 costs at least 45")
tex = a[s+"stress.tex"].decode().splitlines()
nxt = a[s+"next.tex"].decode().splitlines()
assert "Their ranks are all four" in tex[92] and "at most three indices" in tex[95]
assert "f=0" in tex[98] and "b=35" in nxt[33] and "S1" in nxt[33]
assert "S4" in nxt[69] and "at least six" in nxt[71]
assert "S4" not in "\n".join(tex[93:]) and all("S4" not in v for j,v in enumerate(nxt) if j!=69)
print("Source anchors S4 lines 93,96. N1 line 34. N4 lines 70,72.")

def digits(xs):
    return "".join(map(str,xs))

words = ["444444456","444444555"]
rows = {34:json.loads(a[s+"stress.json"])["survivors"],
        35:json.loads(a[s+"next.json"])["survivors"],
        36:json.loads(a["certificates/rows36.json"])["rows"],
        37:json.loads(a["certificates/rows37.json"])["rows"],
        38:json.loads(b["data/rows38.json"]),
        39:json.loads((root/"data/rows39.json").read_bytes())}
assert [len(x) for x in rows.values()] == [26,77,219,533,1441,5105]
ledger = {36:readcsv(a["certificates/branches36.csv"]),
          37:readcsv(a["certificates/branches536.csv"]),
          38:readcsv(b["data/readings1452.csv"]),
          39:readcsv((root/"data/readings5157.csv").read_bytes())}
assert [len(ledger[i]) for i in (37,38,39)] == [536,1452,5157]
baseline = json.loads(a["inherited/core07/plane/frontier/raw.json"])["survivors"]
idx = {34:24,35:72,36:205,37:469,38:1212,39:4193}
for n in range(34,40):
    found = [i for i,x in enumerate(rows[n]) if x[:3]==[3,15,39]]
    assert found == list(range(idx[n]-(n>34),idx[n]+2))
    expected = words if n==34 else ["444444447"]+words
    assert [digits(rows[n][i][3]) for i in found]==expected
    for i in found:
        r,R,S,w,p,freq=rows[n][i]
        assert p == ([6,6,2,0,0] if n==34 else [6,6,2,0,0,0])
        assert freq == [4]*6
        if n==36: assert baseline[i]==[5,R,S,w,p,freq] # 5 is a pencil-cap tag
        if n>=36:
            y, = [v for v in ledger[n] if int(v["raw0"])==i]
            assert [int(y[k]) for k in ("r","R","S")]==[r,R,S]
            assert y.get("a",y.get("ranks")).replace(" ","")==digits(w)
            assert y["rule"]=={36:"skew",37:"skew",38:"stress",39:"K-three"}[n]
            if n>=38:
                assert y["reading1"]=="1"
                assert int(y["parent_raw0" if n==38 else "old38"])==idx[n-1]+i-idx[n]
            if n==38: assert y["proof_id"]=="K"
        d=S-2*R+1
        J=w[0]+w[1]+w[4]
        assert d==10 and J-3==9
        print(n,i,digits(w),y["rule"] if n>=36 else ("S4" if n==34 else "N4"),"d",d,"upper",J-3)

# A separate cap-four use in D37 main Part I with seven bits, not the S4 pair.
mixed = {n:[x for x in ledger[n] if x["orders"].endswith(" 2 2")] for n in (36,37)}
assert not mixed[36]
assert [int(x["raw0"]) for x in mixed[37]]==[397,398,405,406,426,427,448,449]
for x in mixed[37]:
    r,R,S,w,p,freq = rows[37][int(x["raw0"])]
    assert r==3 and p[0]==7 and p[-1]==0 and w[6]==4
    assert (R,S,x["rule"]) in ((14,34,"repeated quadratic factor"),(15,37,"skew"))
print("D37 mixed cubic on seven bits, cap a7=4", [int(x["raw0"]) for x in mixed[37]])

# For nine algebraically independent z_i, det[(-z_i,1,c_i)] on
# each triple is linear in its three different variables. Check coefficients.
V = range(9)
c = (1,2,3,4,5,6,0,0,0)
def independent(t):
    i,j,k = t
    return any((c[j]-c[k], c[k]-c[i], c[i]-c[j]))
triples = list(it.combinations(V,3))
assert [t for t in triples if not independent(t)]==[(6,7,8)]
w = list(map(int,words[1]))
weights = {t:sum(w[i] for i in t) for t in triples if independent(t)}
best = [t for t in weights if weights[t]==max(weights.values())]
assert len(best)==18 and max(weights.values())==14
assert {digits(w[i] for i in V if i not in t) for t in best}=={"444445"}
assert 57**2==3249 and 9*25*15==3375
assert 25*(34*15-sum((15-2*u)**2 for u in w))==3525
print("Counter-control: 18 maximum-weight bases at 14, all residual words 444445, Gram 3249 <= 3375,3525.")

# Independently enumerate every pair of distinct retained triangles, then
# all extra edges allowed by the exact counts. A clique need not be a face.
six = range(6)
edges = set(it.combinations(six,2))
sizes = Counter()
profiles = Counter()
for a0,b0 in it.combinations(it.combinations(six,3),2):
    overlap = len(set(a0)&set(b0))
    required = set(it.combinations(a0,2)) | set(it.combinations(b0,2))
    def freqs(E):
        return tuple(sorted(1+(j in a0)+(j in b0)+sum(j in e for e in E) for j in six))
    forced=freqs(required)
    sizes[overlap,max(forced)] += 1
    if overlap==2: assert forced[-2:]==(6,6)
    for fill in it.combinations(sorted(edges-required),6-len(required)):
        actual=freqs(required|set(fill))
        assert sum(actual)==24
        profiles[overlap,actual]+=1
        # Even the six *largest* ranks would suffice to force disjointness.
        for w0 in words:
            caps=list(map(int,w0[-6:]))
            assert all(x<=y for x,y in zip(actual,caps))==(overlap==0)
assert sizes=={(0,4):10,(1,7):90,(2,6):90}
assert sum(profiles.values())==1000
assert profiles[1,(1,4,4,4,4,7)]==90
assert profiles[2,(2,2,4,4,6,6)]>0
print("Triangle pairs by (overlap,forced maximum)",sorted(sizes.items()))
print("Completed families",sum(profiles.values()),"admissible per word",profiles[0,(4,)*6])
print("Relaxed-cap controls: 144447 allows overlap one, 224466 allows overlap two.")

def partitions(total,n,least):
    if n==1:
        if total>=least: yield (total,)
        return
    for x in range(least,total//n+1):
        for tail in partitions(total-x,n-1,x):
            yield (x,)+tail

def J(a):
    return a[0]+a[1]+a[4]

# No incidence data used in this part.
suffix = [sum(t)-3*J(t) for k in range(9) for t in [(0,)*k+(1,)*(9-k)]]
assert suffix==[0,2,4,3,2,4,3,2,1]
P=list(partitions(39,9,1))
for t in P:
    assert 39-3*J(t)==sum(suffix[i]*(t[i]-t[i-1]) for i in range(1,9))>0
assert len(P)==3060 and max(map(J,P))==12
assert set(digits(t) for t in P if J(t)==12)==set(words+["444444447"])
assert 3*J((4,)*9)==sum((4,)*9) # strictness needs a change of rank
print("Suffix coefficients",suffix,"positive partitions",len(P),"max J",max(map(J,P)))
print("PASS S4 finite checks only. Stress injectivity and the proof by priorities require the ordinary argument.")
