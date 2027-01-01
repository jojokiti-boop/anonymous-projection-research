"""Expand the decision ledger from local D38 data. No review files required."""
import csv,io,json,sys,zipfile
from collections import Counter,defaultdict
from pathlib import Path
def must(ok,reason):
    if not ok: raise ValueError(reason)
def read(p):
    with p.open(encoding='utf-8',newline='') as f:return list(csv.DictReader(f))
def code(rule):
    if rule in ('no-merge','stress','pairing'):return 'K'
    if rule.startswith('fourth'):return 'G'
    if rule.startswith('D-'):return 'D'
    if rule.startswith('cubic-'):return 'C0'
    if rule in ('F10','F11'):return 'F'
    if rule in ('C1','C2'):return 'C12'
    must(rule in ('L3','L4','N6','N19'),'unknown exit')
    return rule
def expand(folder,archive):
    enc=lambda v:' '.join(map(str,v))
    rows=json.loads((folder/'rows38.json').read_bytes())
    with zipfile.ZipFile(archive) as z:
        prev=json.loads(z.read('D37_Rev01_Release/certificates/rows37.json'))['rows']
    loc={str(v):i for i,v in enumerate(prev)}
    ledger=read(folder/'ledger1441.csv')
    must(len(rows)==len(ledger)==1441 and len(loc)==533,'inventory')
    split=defaultdict(list)
    for t in read(folder/'branches.csv'):
        if t['rule'] in ('stress','pairing'):
            split[int(t['raw0'])].append((t['rule'],t['option_e_f_t_b']))
    res=[]
    for i,(t,v) in enumerate(zip(ledger,rows,strict=True)):
        r,R,S,a,p,x=v
        old=loc.get(str(v),'')
        must([str(i),str(r),str(R),str(S),enc(a),enc(p),enc(x),str(int(old!=''))]==
             [t[j] for j in ('raw0','r','R','S','ranks','bits_e_f_t_g_slack','frequencies_or_lower','in37')],'row identity')
        rule=t['final']
        options=[(rule,'')]
        if rule in ('stress','pairing'):
            options=sorted(split.pop(i))
            must(options and (rule=='pairing')==any(o=='pairing' for o,_ in options),'coupled rule')
        elif rule=='D-triangle+quartic':
            must(i==292,'two merges')
            options=[('D-square-quartic','1+4'),('D-triangle','4+4')]
        elif rule in ('D-square-quartic','D-triangle'):
            options=[(rule,'1+4' if rule=='D-square-quartic' else '4+4')]
        must(len(set(options))==len(options)==int(t['readings']),'branch count')
        for j,(name,detail) in enumerate(options,1):
            res.append((i,j,old,r,R,S,enc(a),10-r, R-10+r,code(name),name,detail))
    must(not split,'unconsumed stress rows')
    return res

def validate(res):
    ids=Counter(t[0] for t in res)
    must(len(res)==1452 and sorted(ids)==list(range(1441)),'total')
    must(len(set((t[0],t[1]) for t in res))==1452,'repeated reading')
    must([i for i in ids if ids[i]==2]==[292,644,862,863,886,898,1018,1026,1068,1105,1226],'splits')
    must(len({t[2] for t in res if t[2]!=''})==533 and sum(t[2]!='' for t in res)==536,'parent crosswalk')
    q=[t for t in res if t[4:6]==(11,24)]
    must(len(q)==110 and len({t[0] for t in q})==109 and len({t[0] for t in q if t[2]!=''})==65,'(11,24) totals')
    must(Counter((t[3],t[10]) for t in q)=={(2,'F11'):32,(3,'no-merge'):7,(3,'stress'):71},'physical rank split')
    must({t[0] for t in q if ids[t[0]]>1}=={644},'split at 644')
    g=[t for t in res if t[9]=='G']
    must(len(g)==153 and sum(t[8]<=4 for t in g)==79,'fourth-moment totals')
    must(all((t[8]==5)==(t[10]=='fourth5') and t[8]<=5 for t in g),'normal bounds')
    must(Counter(t[3:6] for t in g if t[8]==5)=={(3,12,27):54,(2,13,30):20},'codimension five')
    must(Counter(t[10] for t in res if t[4:6]==(10,21))=={'F10':64,'L3':12},'F10 referrals')
    must(all(t[8]<=3 for t in res if t[9]=='F'),'F codimension')
    must(all(t[3]==2 for t in res if t[10]=='F11'),'physical rank for F11')
    must(sum(t[9]=='K' for t in res)==819,'stress readings')
    print('1441 indices / 1452 readings. Old 533 / 536. Added 908 / 916.')
    print('(11,24): 109 / 110. Old 65 indices. Rank two 32 F11, rank three 7 no-merge and 70 / 71 stress.')
    print('G: 79 through codimension four. Codimension bound five 54 + 20 = 74. Total 153.')
    print('Readings by proof id',sorted(Counter(t[9] for t in res).items()))
def main():
    root=Path(__file__).resolve().parents[1]
    folder=root/'data'
    res=expand(folder,root/'reference/D37_Rev01_Release.zip')
    validate(res)
    for key in ('duplicate','switch_rank','wrong_normal'):
        bad=list(res)
        if key=='duplicate':bad[-1]=bad[-2]
        else:
            j=next(i for i,t in enumerate(bad) if t[10]==('F11' if key=='switch_rank' else 'fourth5'))
            v=list(bad[j])
            if key=='switch_rank':v[3]=3
            else:v[8]=4
            bad[j]=tuple(v)
        try:validate(bad)
        except ValueError as e:print('rejected',key,str(e))
        else:raise ValueError('control accepted')
    b=io.StringIO(newline='')
    w=csv.writer(b,lineterminator='\n')
    w.writerow(['raw0','reading1','parent_raw0','r','R','S','ranks','first_order_dim_lower','codim_upper','proof_id','rule','option'])
    w.writerows(res)
    content=b.getvalue().encode('ascii')
    if len(sys.argv)==2:
        with Path(sys.argv[1]).open('xb') as dest:dest.write(content)
    else:
        must(content==(folder/'readings1452.csv').read_bytes(),'full reading array')
        print('PASS byte equality readings1452.csv')
if __name__=='__main__':main()
