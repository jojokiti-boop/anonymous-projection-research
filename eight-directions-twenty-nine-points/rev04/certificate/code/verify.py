"""Offline certificate verifier. Run on a fresh certificate directory only."""
import argparse,hashlib,subprocess,sys
from pathlib import Path
if not __debug__:raise SystemExit('use Python without optimization')
p=argparse.ArgumentParser()
g=p.add_mutually_exclusive_group()
for mode in ('hash-only','delta','io','negative'):g.add_argument('--'+mode,action='store_true')
o=p.parse_args()
root=Path(__file__).resolve().parents[1]
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
input_list=(root/'SHA256SUMS').read_text().splitlines()
declared={line[66:]:line[:64] for line in input_list}
assert len(declared)==len(input_list)
all_paths=list(root.rglob('*'))
assert not any(x.is_symlink() for x in all_paths)
assert declared=={x.relative_to(root).as_posix():sha(x) for x in all_paths if x.is_file() and x!=root/'SHA256SUMS'}
print('PASS certificate hashes',len(declared),flush=True)
if o.hash_only:sys.exit(0)
if o.negative:
 import shutil, tempfile
 with tempfile.TemporaryDirectory() as tmp:
  dest=Path(tmp)/'certificate'
  shutil.copytree(root,dest)
  victim=dest/'data/proof213.csv'
  original=victim.read_bytes()
  for action in ('modify','drop','extra'):
   if action=='modify':victim.write_bytes(original+b'x')
   if action=='drop':victim.unlink()
   if action=='extra':(dest/'data/undeclared').write_bytes(b'x')
   s=subprocess.run([sys.executable,'-EB','code/verify.py','--hash-only'],cwd=dest,capture_output=True)
   assert s.returncode and b'AssertionError' in s.stderr,action
   print('REJECT',action)
   victim.write_bytes(original)
 sys.exit(0)
order='review8 routes projectors controls special counts models integer seed four fourplus adjacent cubic seven'.split()
jobs=order[:2] if o.delta else order[:5] if o.io else order
for job in jobs:
 r=subprocess.run([sys.executable,'-EB','code/'+job+'.py'],cwd=root,check=True,stdout=subprocess.PIPE)
 assert r.stdout.decode().splitlines()==(root/'logs'/(job+'.log')).read_text().splitlines(),job
 print('PASS',job,flush=True)
print('Finite programs compared',len(jobs),'of',len(order),'. No check of geometric implications.')
