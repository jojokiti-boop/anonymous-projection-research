#!/usr/bin/env python3
"""Verify the 8D22 release archive offline, Python 3.10+."""
from pathlib import Path
import sys, subprocess, hashlib
root=Path(__file__).resolve().parent

def require(ok,reason):
    if not ok: raise SystemExit("FAIL "+reason)
def main():
    require(sys.version_info[:2]>=(3,10),"requires Python >= 3.10")
    require(__debug__,"omit -O / -OO")
    files=set()
    for line in (root/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        want,rel=line.split("  ",1)
        require(rel not in files and not Path(rel).is_absolute() and '..' not in Path(rel).parts,rel)
        files.add(rel)
        p=root/rel
        require(p.is_file() and not p.is_symlink(),rel)
        require(hashlib.sha256(p.read_bytes()).hexdigest()==want,"digest "+rel)
    print("PASS payload SHA-256",len(files),flush=True)
    for mod in ('tables','crosscheck','audit','face','sharp','incidence','rigid44','compact','edge44','audit_edge','slices','replay','alt','bitslice','controls','prior_check','blind'):
        log='prior' if mod=='prior_check' else mod
        path="code/"+mod+".py"
        log="logs/"+log+".txt"
        require(path in files and log in files,"manifest entry")
        result=subprocess.run([sys.executable,"-E","-B",path],cwd=root,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,encoding='utf-8')
        require(not result.returncode and not result.stderr,path+"\n"+result.stderr)
        require(result.stdout==(root/log).read_text(encoding="utf-8"),"log "+path)
        print("PASS",path,"and",log,flush=True)
    print("PASS offline arithmetic and controls. The ordinary proof remains subject to review.")
if __name__=="__main__":main()

