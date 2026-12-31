#!/usr/bin/env python3
"""Offline reproduction. Python >=3.10, standard library only."""
from pathlib import Path
import sys, hashlib, subprocess

root=Path(__file__).resolve().parent
def fail(message):
    raise SystemExit("ERROR "+message)

def hashes(directory):
    manifest=directory/"SHA256SUMS"
    entries={}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        want,name=line.split("  ",1)
        if name in entries: fail("duplicate "+name)
        entries[name]=want
    for item,want in entries.items():
        source=directory/item
        if not source.is_file(): fail("missing "+item)
        if hashlib.sha256(source.read_bytes()).hexdigest()!=want: fail("digest "+item)
    return entries

def main():
    if sys.version_info < (3,10): fail("requires Python 3.10 or above")
    if not __debug__: fail("omit Python optimization flags")
    if (root/'SHA256SUMS').is_file():
        names=hashes(root)
        print("PASS payload SHA-256",len(names),flush=True)
    else: fail("root SHA256SUMS missing")
    if hashlib.sha256((root/"baseline/verify_rank_table.py").read_bytes()).hexdigest()!="6a44a66940477dbd944728642b816d975d64bf03a1b7acdb8da29f1890cb2381":
        fail("pinned original checker changed")
    print("PASS pinned original checker SHA-256",flush=True)
    targets=[("baseline/verify_rank_table.py",None),("code/audit.py","audit"),
             ("code/check_printed.py","printed"),("code/controls.py","controls"),
             ("code/prior_check.py","prior")]
    for path,log in targets:
        result=subprocess.run([sys.executable,"-E","-B",path],cwd=root,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,encoding='utf-8')
        if result.returncode or result.stderr: fail(path+"\n"+result.stderr)
        if log:
            if result.stdout!=(root/"logs"/(log+".txt")).read_text(encoding="utf-8"):
                fail("output differs for "+path)
        elif result.stdout:
            fail("unexpected baseline output")
        print("PASS",path,flush=True)
    print("PASS exact arithmetic and controls. Ordinary proof requires mathematical review.")
if __name__=="__main__": main()
