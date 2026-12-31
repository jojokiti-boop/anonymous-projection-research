# Build only the selected exact source closure in a new directory.
# Use the precisely pinned prebuilt Mathlib tree and current Lean 4.24.0 Release.
import sys,os,re,subprocess,pathlib,shutil,hashlib
p=pathlib.Path(__file__).resolve().parent;b=pathlib.Path(sys.argv[1]).resolve();b.mkdir()
M=pathlib.Path(os.environ['MATHLIB_ROOT']).resolve();d=p.parent/'dependencies'
for n in ('lean-toolchain','lake-manifest.json'):
 if (M/n).read_bytes()!=(d/n).read_bytes():raise SystemExit('pin mismatch '+n)
env={**os.environ,'LEAN_PATH':':'.join(map(str,[b,M/'.lake/build/lib/lean']+sorted(M.glob('.lake/packages/*/.lake/build/lib/lean'))))}
def run(args,a=0):
 r=subprocess.run(args,cwd=b,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print(r.stdout,end='',flush=True)
 if r.returncode!=a or (a==0 and 'sorryAx' in r.stdout):raise RuntimeError(args)
 return r.stdout
v=run(['lean','--version'])
if '4.24.0' not in v or '797c613eb9b6d4ec95db23e3e00af9ac6657f24b' not in v:raise SystemExit('wrong compiler')
s={x.stem:x for x in p.glob('*.lean')};done=set()
def comp(n):
 if n in done:return
 f=s[n]
 for l in f.read_text().splitlines():
  if l.startswith('import '):
   for x in l[7:].split():
    if x in s:comp(x)
 shutil.copyfile(f,b/f.name);print('SOURCE',n,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
 r=run(['lean','-j2','-DwarningAsError=true','-o',n+'.olean',f.name])
 if n=='ReleaseReadback':
  ax=re.findall(r'depends on axioms: \[([^\]]*)\]',r)
  if len(ax)!=12 or any(set(x.replace(' ','').split(','))-{'Classical.choice','Quot.sound','propext'}for x in ax):raise RuntimeError('axioms')
 done.add(n)
for n in sorted(s):comp(n)
for f in sorted(p.glob('*.lean.fail')):
 shutil.copyfile(f,b/f.stem)
 r=run(['lean','-j2','-DwarningAsError=true',f.stem],1)
 expected={'NegativeEnd.lean.fail':r'error: Tactic `decide` proved that the proposition','NegativeFloor.lean.fail':r'error: unsolved goals','NegativeMass.lean.fail':r'error: unsolved goals'}[f.name]
 if not re.search(re.escape(f.stem)+r':3:\d+: '+expected,r):raise RuntimeError('wrong negative failure '+f.name)
 if len(re.findall(r'error:',r))!=1:raise RuntimeError('unexpected additional errors')
print('PASS',len(done),'modules')
