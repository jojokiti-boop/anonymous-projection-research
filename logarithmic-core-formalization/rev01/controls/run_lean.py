"""Fresh independent build. Run on a copy with absolute mathlib LEAN_PATH."""
from pathlib import Path
import tempfile, os, shutil, subprocess, re, hashlib
root=Path(__file__).resolve().parents[1]
src=root/'proof'
mods='Power Endpoint Tree Layer Slope Cokernel Envelope Mobility Reserve Nullity RealTree Greedy Kraft Assembly Lift Restart Order Space Eval02 Deletion Rigid Scan Jump Principal LocalRank GeoTree Dyadic Budget Finish'.split()
std=mods[:3]
def run(name,bad=False,build=False):
    env=dict(os.environ)
    env['LEAN_PATH']='.' if name in std or name.removeprefix("Check") in std else '.:'+os.environ['LEAN_PATH']
    file=name+'.lean'
    if name!='version':
        p=src/(file+('.fail' if bad else ''))
        if not bad and re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',p.read_text()):
            raise RuntimeError('review source: '+file)
        shutil.copy(p,work/file)
        print('SOURCE',hashlib.sha256((work/file).read_bytes()).hexdigest(),p.name)
    cmd=['lean','-j2']+(['-o',name+'.olean'] if build else [])+([file] if name!='version' else ['--version'])
    print('+',' '.join(cmd),flush=True)
    p=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    out=p.stdout.replace(str(work),'$BUILD')
    print(out,end='')
    print('exit',p.returncode,flush=True)
    if bad:
        if not (p.returncode==1 and 'error' in out and any(w in out for w in ('decide','unsolved goals','type mismatch','Type mismatch','failed'))):
            raise RuntimeError((cmd,'wrong negative diagnostic'))
    elif p.returncode or 'sorryAx' in out:
        raise RuntimeError((cmd,'positive validation failure'))
    return out
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        if '4.24.0' not in run('version'): raise RuntimeError('wrong version')
        for m in mods: run(m,build=True)
        specs=sorted(p.stem for p in src.glob('Check*.lean') if p.stem not in ('CheckCertify','CheckSaturation','CheckPairs','CheckRankSeal','CheckSeal','CheckTrace'))
        for m in specs: run(m)
        extras=sorted(p.stem for p in src.glob('*.lean') if p.stem not in mods and not p.stem.startswith('Check'))
        for m in extras: run(m,build=True)
        mods+=extras
        remaining=sorted(p.stem for p in src.glob('Check*.lean') if p.stem not in specs)
        for m in remaining: run(m)
        specs+=remaining
        neg=sorted(p.name.removesuffix('.lean.fail') for p in src.glob('*.lean.fail'))
        for name in neg:
            print('EXPECTED REJECTION',name)
            run(name,bad=True)
        print('PASS',len(mods),'modules',len(specs),'check files,',len(neg),'expected rejections')
