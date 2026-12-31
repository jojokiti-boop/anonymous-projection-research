#!/usr/bin/env python3
"""Rebuild all 18 CSVs in an initially empty data directory and check fail-closed behavior."""
from pathlib import Path
import shutil, tempfile, subprocess, sys, hashlib
if not __debug__:raise SystemExit("omit -O")
root=Path(__file__).resolve().parents[1]
def run(directory,*args):
    return subprocess.run([sys.executable,*args],cwd=directory,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,text=True,encoding='utf-8')
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'data').mkdir()
    (d/'code').mkdir()
    for name in ('tables','residual','cycles','signs'):
        s=Path('code')/(name+'.py')
        shutil.copy(root/s,d/s)
        proc=run(d,'-E','-B',str(s),'--emit')
        assert proc.returncode==0 and not proc.stderr,proc.stderr
        assert proc.stdout==(root/'logs'/(name+'.txt')).read_text()
    names=sorted(f.name for f in (d/'data').iterdir())
    assert len(names)==18 and names==sorted(f.name for f in (root/'data').glob('*.csv'))
    for name in names:
        f=Path('data')/name
        assert (d/f).read_bytes()==(root/f).read_bytes(),name
    print('PASS all 18 CSVs rebuilt from empty data, identical bytes.')
    shutil.copy(root/'verify.py',d/'verify.py')
    proc=run(d,'-E','-B','-O','verify.py')
    assert proc.returncode and 'omit -O' in proc.stderr
    print('REJECT optimized interpreter in verify.py.')
    p=d/'data'/'residual.csv'
    (d/'SHA256SUMS').write_text(hashlib.sha256(p.read_bytes()).hexdigest()+'  data/residual.csv\n')
    p.write_bytes(p.read_bytes().replace(b'20,58,38,31,38,37,1',b'20,58,38,31,38,38,0'))
    proc=run(d,'-E','-B','verify.py')
    assert proc.returncode and 'digest data/residual.csv' in proc.stderr
    proc=run(d,'-E','-B','code/residual.py')
    assert proc.returncode and 'residual' in proc.stderr
    print('REJECT changed bound at (20,58) via both SHA-256 and regeneration.')

