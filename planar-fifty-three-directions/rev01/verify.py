from pathlib import Path
import hashlib,sys,subprocess
root=Path(__file__).resolve().parent
if sys.version_info[:2]<(3,10) or not __debug__:
    raise SystemExit('FAIL use Python>=3.10 without optimization')
seen=set()
for line in (root/'SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    p=Path(name)
    if p.is_absolute() or '..' in p.parts or name in seen:
        raise SystemExit('FAIL manifest path')
    target=root/p
    if not target.is_file() or target.is_symlink() or hashlib.sha256(target.read_bytes()).hexdigest()!=digest:
        raise SystemExit('FAIL digest '+name)
    seen.add(name)
print('PASS payload SHA-256',len(seen))
for mod,log in [('check_fan','fan'),('check_pencils','pencils'),('profile_controls','profile_controls'),('prior_ls','prior_ls')]:
    r=subprocess.run([sys.executable,'-E','-B',mod+'.py'],cwd=root/'code',text=True,capture_output=True)
    if r.returncode or r.stderr or r.stdout!=(root/'logs'/f'{log}.txt').read_text():
        raise SystemExit('FAIL '+mod+' '+r.stderr)
    print('PASS',mod)
print('PASS finite certificates; ordinary theorem not formally verified')
