"""Run offline from any working directory. Writes only to a temporary tree."""
import argparse,hashlib,json,shutil,subprocess,sys,tempfile,zipfile
from pathlib import Path
root=Path(__file__).resolve().parent
def must(ok,msg):
    if not ok:raise ValueError(msg)
def run(*args):
    subprocess.run([sys.executable,'-B',*args],check=True)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--generate',action='store_true',help='also run the independent degree-ordered search')
    ap.add_argument('--hybrid',action='store_true',help='also run public arithmetic plus C++17 graph search')
    ap.add_argument('--original',action='store_true',help='also run unmodified public raw(38), slower')
    cfg=ap.parse_args()
    z=root/'reference/D37_Rev01_Release.zip'
    must(hashlib.sha256(z.read_bytes()).hexdigest()=='072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a','public archive')
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        with zipfile.ZipFile(z) as f:f.extractall(w)
        p=w/'D37_Rev01_Release'
        c=w/'check';d=w/'data';d.mkdir()
        shutil.copytree(root/'check',c)
        inp=d/'rows38.json'
        shutil.copyfile(root/'data/rows38.json',inp)
        run(p/'verify.py')
        run(c/'check_low.py',p)
        run(c/'check.py',inp,d)
        run(c/'dense.py',inp,'--csv',d/'dense.csv','--compare',root/'data/dense.csv')
        run(c/'rational.py')
        run(c/'paired.py',inp,d/'branches.csv')
        paths=[]
        if cfg.generate:
            paths.append(w/'raw_independent.json')
            run(c/'independent.py',inp,'--write',paths[-1])
        if cfg.hybrid:
            paths.append(w/'raw_hybrid.json')
            run(c/'hybrid.py',p,inp,paths[-1])
        if cfg.original:
            paths.append(w/'raw.json')
            run('-c',"import json,sys;sys.path.insert(0,sys.argv[1]);import generate;json.dump(generate.raw(38)['rows'],open(sys.argv[2],'w'))",p/'tests',paths[-1])
        run(c/'master.py',z,*paths)
        for filename in ('high.csv','branches.csv','dense.csv','ledger1441.csv'):
            must((d/filename).read_bytes()==(root/'data'/filename).read_bytes(),filename)
            print("byte equality",filename)
        run(p/'verify.py')
        print("PASS. Ordinary geometric implications are outside this computation.")
if __name__=='__main__':main()
