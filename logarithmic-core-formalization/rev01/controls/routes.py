"""Selected paths within the elaborated project dependency graph. Metadata audit only."""
from pathlib import Path
import sys
from collections import defaultdict
root=Path(__file__).resolve().parents[1]
src=(Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs/lean-build.log')
G=defaultdict(set)
for s in src.read_text().splitlines():
    if s.startswith('F6EDGE '):
        _,a,b=s.split();G[a].add(b)
    if s.startswith('F6COUNT '):count=int(s.split()[1])
def reach(start):
    seen=set();todo=[start]
    while todo:
        v=todo.pop()
        if v in seen:continue
        seen.add(v)
        todo.extend(G[v])
    return seen
targets=['rank','strict','dyadic','certified']
D={t:reach('F6.Geo.separate_'+t) for t in targets}
def test(c,t):
    if not c:raise ValueError(t)
test(len(set.union(*D.values()))==count,'reachability')
lines=['reference\t'+'\t'.join(targets)]
def probe(name,mask):
    m=''.join(str(int('F6.'+name in D[t])) for t in targets)
    print(m,name)
    test(m==mask,name)
    lines.append('F6.'+name+'\t'+'\t'.join(m))
for name in ['actual_budget','Space.jump','Space.rank_pair','Scan.principal','Scan.actual_scan','generic_projections','deletion_mobile','homotopy_embedding','Geo.charge_subset','Geo.separate']:
    probe(name,'1111')
for name in ['Pairs.sharp_prefix','Pairs.size_bound','Pairs.saturation','Pairs.all_ladders','Saturation.ladder_pow','Saturation.no_flat_flow','Restart.rank_ladder']:
    probe(name,'1000')
for name in ['Restart.strict_ladder','Restart.flat_branch','Restart.no_flat']:
    probe(name,'0110')
probe('Geo.real_certificates','0001')
probe('Geo.certify_subtree','0001')
probe('Geo.sibling_cap','1110')
probe('Geo.split_gap','1110')
probe('Geo.variable_separates','1100')
print('Elaborated names',count,'edges',sum(map(len,G.values())))
print('Reachable names',{t:len(d) for t,d in D.items()})
print('PASS selected paths, order',targets)
if '--export' in sys.argv:(root/'certificates/paths.tsv').write_text('\n'.join(lines)+'\n')
elif len(sys.argv)==1:test((root/'certificates/paths.tsv').read_text().splitlines()==lines,'export')
