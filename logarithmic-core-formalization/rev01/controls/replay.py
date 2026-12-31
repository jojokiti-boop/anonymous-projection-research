"""Offline read-back, log inspection and regeneration of exact certificates in a fresh directory."""
import sys,hashlib,tempfile,subprocess,zipfile,shutil,platform
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def need(c,s):
    if not c:raise RuntimeError(s)
def digest(b):return hashlib.sha256(b).hexdigest()
def run(path,*args):
    print('+ python -B',path.name,*args,flush=True)
    subprocess.run([sys.executable,'-B',str(path),*args],check=True)
def main():
    print(platform.python_version())
    if (root/'SHA256SUMS').exists():
        hlist=(root/'SHA256SUMS').read_text().splitlines()
        for r in hlist:
            h,p=r.split('  ',1)
            need(digest((root/p).read_bytes())==h,p)
        print('Outer SHA-256 entries verified',len(hlist))
    # A reader may add a freshly generated transcript to a disposable copy.
    if (root/'logs/lean-build.log').is_file():
        for name in ['inspect_lean','routes']:
            run(root/'controls'/(name+'.py'))
    else:
        print('No runtime transcript supplied; finite-only replay (Lean not invoked).')
    for name in ['ladder','generic_check','prior_check']:
        data=subprocess.check_output([sys.executable,'-B',str(root/'controls'/(name+'.py'))])
        import json
        target={'ladder':'ladder','generic_check':'generic','prior_check':'prior_check'}[name]
        need(json.loads(data)==json.loads((root/'certificates'/(target+'.json')).read_bytes()),'earlier control '+name)
        print('PASS included earlier control',name)
    for name in ['verify','check_extra']:
        run(root/'calculations'/(name+'.py'))
    if '--quick' in sys.argv:
        print('PASS quick checks only');return
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp)
        shutil.copytree(root/'calculations',out/'calculations')
        (out/'certificates').mkdir()
        for name in ['optimal','extra','continuous','rigidity']:
            run(out/'calculations'/(name+'.py'))
        for name in ['bands','extra','continuous','rigidity']:
            target=Path('certificates')/(name+'.json')
            need((root/target).read_bytes()==(out/target).read_bytes(),str(target))
            print('exact replay',target,digest((out/target).read_bytes()))
    print('PASS full offline certificate replay (no compiler invocation)')
if __name__=='__main__':main()
