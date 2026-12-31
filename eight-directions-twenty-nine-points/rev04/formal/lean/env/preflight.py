"""Offline binary and search-path preflight. Run only from a checked distribution."""
from pathlib import Path
import os, sys, subprocess, hashlib, shutil,csv
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
lean=Path(shutil.which('lean'))
base=Path(os.environ['MATHLIB']).resolve()
tool=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
print(subprocess.check_output(['lean','--version'],text=True).strip())
assert sha(lean)=='8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c'
assert sha(base/'lake-manifest.json')==sha(here/'mathlib-lake-manifest.json')=='d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8'
names={r['name'] for r in csv.DictReader((here/'isolated_pins.csv').open())}-{'mathlib'}
packages=base/'.lake/packages'
assert names=={p.name for p in packages.iterdir()}
paths=[p/'.lake/build/lib/lean' for p in [base]+[packages/k for k in sorted(names)]]+[tool/'lib/lean']
assert (paths[0]/'Mathlib.olean').is_file() or (paths[0]/'Mathlib').is_dir()
assert all(not (p/'FetchLean.olean').exists() for p in paths)
print('PASS binary and manifest pins. FetchLean.olean absent in',len(paths),'candidate roots. No compile or source identity finding.')
