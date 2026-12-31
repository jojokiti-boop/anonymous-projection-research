"""Check the complete extracted inventory with Python's standard library."""
from pathlib import Path
import csv, hashlib, re

root=Path(__file__).resolve().parent
def require(ok,why):
    if not ok:
        raise ValueError(why)

def verify():
    paths=list(root.rglob('*'))
    require(not any(p.is_symlink() for p in paths),'symbolic link')
    actual={p.relative_to(root).as_posix():p for p in paths if p.is_file()}
    sums={}
    for rec in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        h,p=rec.split('  ',1)
        require(p not in sums and re.fullmatch('[0-9a-f]{64}',h),rec)
        sums[p]=h
    require(set(sums)==set(actual)-{'SHA256SUMS'},'unexpected or missing files')
    for p,h in sums.items():
        require(hashlib.sha256(actual[p].read_bytes()).hexdigest()==h,p)
    with (root/'FILES.csv').open(encoding='utf-8',newline='') as f:
        records=list(csv.DictReader(f))
    require([r['path'] for r in records]==sorted(set(sums)-{'FILES.csv'}),'inventory coverage')
    for r in records:
        p=r['path']
        require(int(r['bytes'])==actual[p].stat().st_size and r['sha256']==sums[p],p)
    print('PASS',len(actual),'files in the tree,',len(sums),'verified hashes,',len(records),'payload sizes')
if __name__=='__main__':
    verify()
