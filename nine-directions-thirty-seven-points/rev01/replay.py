"""Run from the extracted tree without modifying inputs or creating logs in it."""
from pathlib import Path
import sys,subprocess,json,argparse
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p/'controls'))
from expected import check
from verify import verify
parser=argparse.ArgumentParser()
parser.add_argument('--full',action='store_true',help='also regenerate 36/37 rows, enumerate E6 and run the appendix drivers')
args=parser.parse_args()
if not __debug__:raise ValueError('assertions must be on')
verify()
def run(name,*extra,key=None):
    src=p/name
    print('RUN',name,*extra,flush=True)
    ret=subprocess.run([sys.executable,'-Bu',src.name,*extra],cwd=src.parent,stdout=subprocess.PIPE,check=True)
    print(ret.stdout.decode(),end='')
    if key: check(key,ret.stdout)
run('inherited/audit.py')
run('tests/replay.py',*(['--full'] if args.full else []))
run('tests/integer.py')
run('inherited/core06/plane/stress/fano.py',key='fano')
run('examples/overlap.py')
for f in ('inherited/core06/plane/stress/fano.json','examples/overlap.json'):
    d=json.loads((p/f).read_bytes())
    if 'nodes' in d:x,y,z,t,n=d['positive'],d['negative'],d['nodes'],d['separating_node'],59
    else:x,y,z,t,n=d['X'],d['Y'],d['z'],d['extra'],30
    def project(rows,t):return sorted(a+t*b for a,b in rows)
    assert sorted(x)!=sorted(y) and len(x)==len(y)==n
    assert all(project(x,h)==project(y,h) for h in z)
    assert project(x,t)!=project(y,t)
    damaged=[[x[0][0]+1,x[0][1]],*x[1:]]
    assert all(project(damaged,h)!=project(y,h) for h in z)
    print('Direct dot products',n,'per sign, equal at',z,'different at',t,'one-coordinate mutation rejected on all rows')
if args.full:
    run('inherited/core06/plane/edge/check_edge.py',key='edge')
    for script in ['inherited/core06/plane/stress/replay.sh',
                   'inherited/core07/plane/frontier/replay.sh']:
        print('RUN',script,flush=True)
        subprocess.run(['bash',str(p/script)],cwd=p,check=True)
verify()
print('PASS complete finite replay' if args.full else 'PASS standard finite replay')
