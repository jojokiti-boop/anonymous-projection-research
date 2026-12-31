"""Confirm archive sources, positive elaboration, expected rejections and exported declarations."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import re,sys
root=Path(__file__).resolve().parents[1]
src=root/'proof'
log=(root/'logs/lean-build.log').read_text()
def check(c,msg):
    if not c:raise ValueError(msg)
check('797c613eb9b6d4ec95db23e3e00af9ac6657f24b' in log,'compiler')
files=sorted(src.glob('*.lean*'))
N=sum(p.suffix=='.lean' for p in files)
T=sum(p.name.startswith('Check') for p in files)
R=len(files)-N
check(log.endswith(f'PASS {N-T} modules {T} check files, {R} expected rejections\n'),'incomplete')
check(log.count('\nexit 0\n')==N+1 and log.count('\nexit 1\n')==R,'exit count')
check('sorryAx' not in log and 'warning:' not in log and 'error' not in log.split('EXPECTED REJECTION')[0].lower(),'diagnostic')
check(log.count('\nSOURCE ')==len(files),'sources')
imports=['source\tdirect import']
for p in files:
    check('SOURCE '+sha256(p.read_bytes()).hexdigest()+' '+p.name+'\n' in log,p.name+' source mismatch')
    for mod in re.findall(r'^import (\S+)',p.read_text(),flags=re.M):imports.append(p.name+'\t'+mod)
    if p.suffix=='.fail':
        section=log.split('EXPECTED REJECTION '+p.name.removesuffix('.lean.fail')+'\n')[1].split('exit 1')[0]
        check('is false' in section or '⊢ False' in section,p.name+' wrong reason')
ax=['declaration\taxioms\tcheck file']
names=set();counts=Counter()
for line in log.splitlines():
    if line.startswith('SOURCE '):file=line.split()[-1]
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)",line)
    if m:
        name=m.group(1)
        attrs=m.group(2).split(', ') if m.group(2) else []
        check(set(attrs)<={'Classical.choice','propext','Quot.sound'},name+' axiom')
        if name in names:
            check(name=='F6.Scan.profile_from_budget',name+' repeated');continue
        names.add(name);counts.update(attrs)
        ax.append(name+'\t'+(','.join(attrs) or 'none')+'\t'+file)
expected=sum(len(re.findall(r'^#print axioms ',p.read_text(),flags=re.M)) for p in src.glob('Check*.lean'))
check(len(names)==expected,(len(names),expected))
for name in ['F6.Geo.'+s for s in ('simultaneous','separate_strict','separate_dyadic','sample','real_certificates','separate_certified')]+['F6.Pairs.sharp_prefix','F6.actual_budget','F6.Restart.strict_ladder','F6.Saturation.strict_of_saturated']:
    check(name in names,name)
for target,lines in [('certificates/axioms.tsv',ax),('dependencies/imports.tsv',imports)]:
    path=root/target;s='\n'.join(lines)+'\n'
    if '--export' in sys.argv:path.write_text(s)
    else:check(path.read_text()==s,target)
    print(target,len(lines)-1)
print('Axiom frequencies',dict(counts))
print(log.splitlines()[-1],len(files),'source hashes verified')
