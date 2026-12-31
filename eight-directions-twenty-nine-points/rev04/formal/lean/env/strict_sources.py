"""Offline fixed-version check. Audit a source inventory or extract a fresh source-only reference."""
import argparse,csv,hashlib,os,tarfile
from pathlib import Path
def digest(data):return hashlib.sha256(data).hexdigest()
def need(t,msg):
 if not t: raise SystemExit(msg)
a=argparse.ArgumentParser()
a.add_argument('pins',type=Path,help='nine pinned local tar archives')
g=a.add_mutually_exclusive_group(required=True)
g.add_argument('--tree',type=Path,help='test Mathlib and packages at their real location')
g.add_argument('--isolate',type=Path,help='write only the scoped source reference to a NEW directory')
s=a.parse_args()
here=Path(__file__).resolve().parent
rows=list(csv.DictReader((here/'isolated_pins.csv').open()))
need(len(rows)==9 and len({r['name'] for r in rows})==9,'invalid pins')
root=s.tree or s.isolate
if s.isolate:root.mkdir(exist_ok=False)
def scoped(k):return k.endswith('.lean') or k in ('lakefile.toml','lean-toolchain','lake-manifest.json')
def sources(base):
 for path,dirs,files in os.walk(base):
  dirs[:]=[d for d in dirs if d not in ('.git','.lake')]
  for sub in dirs:
   need(not (Path(path)/sub).is_symlink(),'nested directory symlink: check in a plain tree')
  for f in files:
   p=Path(path)/f
   if scoped(p.relative_to(base).as_posix()):yield p
def compare(expect,found):
 return sorted(set(expect)-found.keys()),sorted(set(found)-expect.keys()),sorted(k for k in set(expect)&found.keys() if expect[k]!=found[k])
bad=0;seen=0;lean=0
for r in rows:
 n=r['name'];p=s.pins/r['archive']
 need(digest(p.read_bytes())==r['sha256'],'archive hash mismatch '+n)
 t=root if n=='mathlib' else root/'.lake/packages'/n
 expected={}
 with tarfile.open(p,'r:gz') as z:
  need(z.pax_headers.get('comment')==r['tar_pax_commit'],'commit mismatch '+n)
  for m in z:
   if not m.isfile():continue
   k=m.name.split('/',1)[1]
   if not scoped(k):continue
   need('..' not in Path(k).parts and not Path(k).is_absolute() and '\\' not in k and k not in expected,'bad member')
   val=z.extractfile(m).read()
   expected[k]=digest(val)
   if s.isolate:
    dest=t/k;dest.parent.mkdir(exist_ok=True,parents=True)
    with dest.open('xb') as fp:fp.write(val)
 need(len(expected)==int(r['checked_files']),'count mismatch '+n)
 seen+=len(expected);lean+=sum(k.endswith('.lean') for k in expected)
 found={p.relative_to(t).as_posix():digest(p.read_bytes()) for p in sources(t)}
 missing,extra,diff=compare(expected,found)
 print(n,len(expected),'missing',len(missing),'extra',len(extra),'modified',len(diff))
 for kind,keys in [('MISSING',missing),('EXTRA',extra),('MODIFIED',diff)]:
  for k in keys: print(kind,n,k,found.get(k,'-'))
 bad+=len(missing)+len(extra)+len(diff)
others=sorted({p.name for p in (root/'.lake/packages').iterdir()}-{r['name'] for r in rows})
if others: print('EXTRA packages',others);bad+=len(others)
print('expected scoped files',seen,'including lean',lean)
need((seen,lean)==(8038,8013),'bad scope')
if bad:print('FAIL strict inventory',bad);raise SystemExit(3)
print('PASS scoped source inventory only. No binaries checked or rebuilt.')
