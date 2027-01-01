"""Local consistency checks for the S4 correction. No files are changed.
Copyright (c) 2027 Kotaro Tanzawa. MIT License. See terms/MIT.txt.
Usage: python3 -B verify.py [D37_Rev01_Release.zip | D38_Rev01_Release.zip]
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from io import BytesIO
from zipfile import ZipFile
from zlib import crc32
import csv
import difflib
import sys

ROOT = Path(__file__).resolve().parent
D37 = "072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a"
D38 = "b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45"
OLD = "29ea90383df5f014fcd8b24ddb0fd491d74afed177ad2e12e706df42678d7453"
NEW = "2f2765051d3f44264d1cdfce00c1353ea3f7548c1e9d296426fac97f2f4ad2be"
PATH = "inherited/core06/plane/stress/stress.tex"


def require(ok, reason):
    if not ok:
        raise SystemExit("FAIL " + reason)


def digest(data):
    return sha256(data).hexdigest()


def inventory():
    files = {q.relative_to(ROOT).as_posix(): q.read_bytes()
             for q in ROOT.rglob("*") if q.is_file()}
    manifest = files.pop("SHA256SUMS").decode("utf-8")
    expected = "".join(f"{digest(v)}  {k}\n" for k, v in sorted(files.items()))
    require(manifest == expected, "file set or SHA-256")
    index = files.pop("FILES.csv")
    rows = list(csv.DictReader(index.decode("utf-8").splitlines()))
    require([r["path"] for r in rows] == sorted(files), "inventory order")
    for r in rows:
        b = files[r["path"]]
        require(int(r["bytes"]) == len(b) and r["sha256"] == digest(b)
                and r["crc32"] == f"{crc32(b):08x}", "inventory entry")
    print("Checksums verified for", len(files), "payload files and the inventory.")


def finite():
    # The determinant coefficients are the three differences (up to sign).
    c = (1, 2, 3, 4, 5, 6, 0, 0, 0)
    a = (4,) * 6 + (5,) * 3
    triples = list(combinations(range(9), 3))
    bad = [t for t in triples if len({c[i] for i in t}) == 1]
    require(len(triples) == 84 and bad == [(6, 7, 8)], "dependent triples")
    w = {t: sum(a[i] for i in t) for t in triples if t not in bad}
    leaders = [t for t in w if w[t] == max(w.values())]
    require(max(w.values()) == 14 and len(leaders) == 18, "maxima")
    for t in leaders:
        require([v for i, v in enumerate(a) if i not in t] == [4]*5 + [5],
                "complement")
    print("84 triples, one dependent, 18 maximum bases of weight 14, all leave 444445.")
    counts = Counter()
    for t, u in combinations(combinations(range(6), 3), 2):
        edges = set(combinations(t, 2)) | set(combinations(u, 2))
        common = set(t) & set(u)
        freq = [1 + (i in t) + (i in u) + sum(i in e for e in edges)
                for i in range(6)]
        counts[len(common)] += 1
        if common:
            require(all(freq[i] == (7 if len(common) == 1 else 6)
                        for i in common), "shared vertex")
        else:
            require(len(edges) == 6 and freq == [4]*6, "disjoint triangles")
    require(counts == {0: 10, 1: 90, 2: 90}, "incidence totals")
    print("190 pairs. Disjoint 10, vertex only 90, edge 90.")


def member(data, name):
    with ZipFile(BytesIO(data)) as z:
        keys = [k for k in z.namelist() if k.endswith("/" + name)]
        require(len(keys) == 1 and z.testzip() is None, "original archive")
        return z.read(keys[0])


def compare(data):
    if digest(data) == D38:
        data = member(data, "reference/D37_Rev01_Release.zip")
        print("D38 Rev01 verified. Reading its embedded D37 Rev01.")
    require(digest(data) == D37, "expected the pinned D37 or D38 Rev01 ZIP")
    raw = member(data, PATH)
    require(digest(raw) == OLD, "old source")
    x = raw.decode("utf-8").splitlines(True)
    paper = (ROOT / "Corrigendum.tex").read_bytes()
    require(all(paper.count(x[i].encode("utf-8")) == 1 for i in (92, 95)),
            "two quoted paragraphs")
    repair = (ROOT / "Repair.tex").read_bytes().decode("utf-8")
    y = x[:92] + repair.splitlines(True) + x[96:]
    diff = difflib.unified_diff(x, y, "a/" + PATH, "b/" + PATH)
    require("".join(diff).encode() == (ROOT / "S4.patch").read_bytes(),
            "exact change at lines 93-96")
    require(digest("".join(y).encode()) == NEW, "replacement source")
    print("D37 Rev01, quotation, replacement and exact diff verified in memory.")


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "expected at most one release ZIP")
    inventory()
    finite()
    if len(sys.argv) == 2:
        compare(Path(sys.argv[1]).read_bytes())
    else:
        print("Source comparison skipped. Supply either original release ZIP.")
    print("PASS local checks only. Geometric implications require the proof.")
