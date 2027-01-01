"""Offline D39 audit. No writes to input archives."""
import argparse, hashlib, json, subprocess, sys, tempfile, zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
p=Path(__file__).resolve().parent
data=p/'data'
rows=data/'rows39.json'
ref=p/'reference/D38_Rev01_Release.zip'
py=[sys.executable,'-B']
def ok(b,msg):
    if not b: raise RuntimeError(msg)
def digest(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def git(x):
    if x.is_file():what,b=b'blob',x.read_bytes()
    else:
        what=b'tree'
        b=b''.join((b'40000 ' if item.is_dir() else b'100644 ')+item.name.encode()+b'\x00'+git(item)
                   for item in sorted(x.iterdir(),key=lambda s:s.name+('/' if s.is_dir() else '')))
    return hashlib.sha1(what+b' '+str(len(b)).encode()+b'\x00'+b).digest()
def source(z,dest):
    with zipfile.ZipFile(z) as f:
        ok(f.testzip() is None,'CRC')
        ok(len(f.namelist())==len(set(f.namelist())),'duplicate archive members')
        f.extractall(dest)
def job(args):
    r=subprocess.run(py+list(args),capture_output=True,text=True,cwd=p)
    if r.returncode:raise RuntimeError(str(args[0])+'\n'+r.stdout+'\n'+r.stderr)
    return '--- '+Path(args[0]).name+'\n'+r.stdout
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--full',action='store_true',help='including three enumeration routes and D38 regeneration')
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--focused',action='store_true',help='only source anchors, ranks, controls and count joins')
    a=ap.parse_args()
    if a.focused and a.full:ap.error('choose focused or full')
    ok(not sys.flags.optimize,'use an ordinary Python interpreter')
    m=p/'SHA256SUMS'
    if m.exists():
        q=[(digest(z),z.relative_to(p).as_posix()) for z in sorted(p.rglob('*')) if z.is_file() and z!=m and '__pycache__' not in z.parts]
        ok(m.read_bytes()==''.join(h+'  '+n+'\n' for h,n in q).encode(),'manifest')
        print('manifest verified',len(q))
    else:raise RuntimeError('missing SHA256SUMS')
    ok(ref.stat().st_size==2795674 and digest(ref)=='b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45','D38 fixed ZIP')
    if a.focused:
        for task in ('scope','s4_trace','dependencies'):
            print(job((p/'tests'/(task+'.py'),)).rstrip(),flush=True)
        print('PASS D39 Rev01 focused checks only')
        return
    with tempfile.TemporaryDirectory() as d:
        d=Path(d); source(ref,d)
        parent=d/'D38_Rev01_Release'
        g=sorted([[s.name,git(s).hex(),s.stat().st_size if s.is_file() else 0] for s in parent.iterdir()])
        ok(g==sorted(json.loads((p/'reference/github_tree.json').read_bytes())),'parent Git objects')
        print('D38 fixed reference and Git entries verified',len(g),flush=True)
        source(parent/'reference/D37_Rev01_Release.zip',d)
        old=d/'D37_Rev01_Release'
        jobs=[('scope.py',),('span_control.py',),('slice_control.py',),('poles.py',),('three.py',),('s4_trace.py',),('dual39.py',),('mass9.py',),(parent/'verify.py',),('low39.py',rows,ref),('stress39.py',rows,d/'stress.csv'),
              ('stress39_check.py',rows,data/'stress39.csv'),('dense39.py',rows,'--compare',data/'dense.csv'),
              ('alt39.py',rows,data/'dense.csv'),('ledger.py',),('cover.py',),('boundary.py',),('transfer.py',),('dependencies.py',),(old/'tests/census.py',)]
        if a.full:
            jobs=[('degree.py',rows),('secondary.py',old,rows,d/'second.json'),('third.py',),(parent/'replay.py','--generate','--hybrid')]+jobs
        jobs=[(p/'tests'/v[0],*v[1:]) for v in jobs]
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for result in pool.map(job,jobs):print(result.rstrip(),flush=True)
        ok((d/'stress.csv').read_bytes()==(data/'stress39.csv').read_bytes(),'stress bytes')
        if a.full:ok((d/'second.json').read_bytes()==rows.read_bytes(),'hybrid row bytes')
    print('PASS D39 Rev01','full' if a.full else 'certificate','finite checks only')
if __name__=='__main__':main()
