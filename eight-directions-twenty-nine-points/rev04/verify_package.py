"""Offline structural check. Compare the archive to its outside digest first.
Run python3 -EB verify_package.py [--negative] from a clean extraction.
All mutation tests take place in temporary directories.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import shutil
import tempfile

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def listed(manifest):
    lines = manifest.read_text(encoding="utf-8").splitlines()
    require(all(re.fullmatch(r"[0-9a-f]{64}  .+", line) for line in lines),
            f"invalid line in {manifest.name}")
    paths = {line[66:]: line[:64] for line in lines}
    require(len(lines) == len(paths) == len({k.casefold() for k in paths}),
            f"duplicate path in {manifest.name}")
    return paths

def tree(root):
    paths = list(root.rglob("*"))
    require(not any(p.is_symlink() or not (p.is_file() or p.is_dir()) for p in paths),
            "symlink or unsupported file")
    wanted = listed(root / "SHA256SUMS")
    actual = {p.relative_to(root).as_posix(): digest(p)
              for p in paths if p.is_file() and p != root / "SHA256SUMS"}
    require(wanted == actual, "file set or digest")
    dirs = {p.relative_to(root).as_posix() for p in paths if p.is_dir()}
    expected = {p.as_posix() for k in wanted for p in Path(k).parents if p != Path(".")}
    require(dirs == expected, "directory set")
    return set(actual) | {"SHA256SUMS"}

def check(root):
    items = tree(root)
    cert = tree(root / "certificate")
    formal = root / "formal/lean"
    appendix = tree(formal)
    dependencies = listed(formal / "input-sources.sha256")
    used = {x for x in appendix if x.startswith("sources/") and x.endswith(".lean")}
    require(used | {"Review28.lean"} == set(dependencies), "module inventory")
    require(all(digest(formal / k) == h for k,h in dependencies.items()), "module digest")
    with (root / "FILES.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    require([r["path"] for r in rows] == sorted(items), "index paths")
    require(all(r["role"] and r["terms"] and r["notice"] in items for r in rows),
            "index references")
    require((len(items),len(cert),len(appendix),len(dependencies)) == (123,50,43,23),
            "counts")
    return len(items),len(cert),len(appendix),len(dependencies)

def negative(root):
    for kind, target, expected in [
        ("modify","paper/8D29R4.tex","file set or digest"),
        ("remove","formal/lean/Review28.lean","file set or digest"),
        ("add","certificate/data/extra.csv","file set or digest"),
        ("directory","paper/unlisted","directory set"),
        ("notice","THIRD-PARTY/Mathlib-LICENSE.txt","file set or digest"),
        ("nested manifest","formal/lean/SHA256SUMS","file set or digest")
    ]:
        with tempfile.TemporaryDirectory() as work:
            dest = Path(work) / "copy"
            shutil.copytree(root,dest)
            victim = dest / target
            if kind == "directory":
                victim.mkdir()
            elif kind in {"remove","notice"}:
                victim.unlink()
            else:
                with victim.open("ab") as f:
                    f.write(b"!")
            try:
                check(dest)
            except ValueError as error:
                require(str(error)==expected, f"unexpected failure in {kind}")
                print("REJECT", kind, target)
            else:
                raise RuntimeError(f"mutation accepted in {kind}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative",action="store_true")
    options = parser.parse_args()
    base = Path(__file__).resolve().parent
    print("PASS package, certificate, appendix, input modules", *check(base))
    if options.negative:
        negative(base)

