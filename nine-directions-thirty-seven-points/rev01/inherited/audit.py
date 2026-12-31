"""Short checks for Parts II through VII, using fixed tables."""
from pathlib import Path
import sys, subprocess, json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'controls'))
from expected import check
p=here/'core06/plane'
v=here/'core07/plane/frontier'
def need(test,msg):
    if not test: raise ValueError(msg)
def compare(folder,src,key):
    r=subprocess.run([sys.executable,'-B',src],cwd=folder,stdout=subprocess.PIPE,check=True)
    check(key,r.stdout)
def load(f):
    return json.loads(f.read_text(encoding='utf8'))
for f in ['check_plane.py','plane.json','edge/edge.json']:
    need((p/f).read_bytes()==(v/'base'/Path(f).name).read_bytes(), f)
need((p/'edge/check_edge.py').read_bytes().replace(b'folder.parent',b'folder')==(v/'base/check_edge.py').read_bytes(),'import path')
bounds=load(p/'plane.json')
for m,r,k in [(4,2,5),(5,2,6),(6,2,9),(7,2,14),(8,2,21),(9,2,33),(9,4,45)]:
    need(bounds[str(m)]['by_rank'][str(r)][3]==k,(m,r,k))
    print('B(%d,%d) = %d from P11'%(m,r,k))
need(len(load(p/'edge/edge.json')['rank21'])==6,'E6')
need(len(load(v/'raw.json')['survivors'])==219,'P7.3')
need(len(load(v/'remaining.json'))==14,'P7.10')
compare(p/'stress','verify_endpoints.py','verify_endpoints')
compare(v,'audit36.py','audit')
compare(v,'density.py','density')
base=here.parent/'certificates'
need(load(p/'edge/edge.json')['rank21']==load(base/'E6.json'),'E6 correspondence')
raw=load(v/'raw.json')['survivors']
adjusted=sorted([[2 if tag==2 else 3,*rest] for tag,*rest in raw])
need(adjusted==load(base/'rows36.json')['rows'],'219 raw rows at 36')
for n,(r,a,b,word) in enumerate(load(base/'routing.json')['endpoint'][0]):
    need([r,a,b,list(map(int,word))]==load(v/'remaining.json')[n],'14 words at 36')
print('PASS both 36-point ledgers, all 219 rows at the same rank convention, 14 endpoint tags')
print('PASS inherited counts and checks with negative controls. Raw coverage and ordinary geometric implications are separate.')
