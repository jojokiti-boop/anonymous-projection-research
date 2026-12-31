"""The printed index is populated only from the 52-tag CSV."""
from pathlib import Path
import csv
def tab(root):
    d={}
    for x in csv.DictReader((root/'certificates/routes52.csv').open()):
        k=(x['route'],int(x['R']),int(x['S']),x['a'])
        j=list(map(int,x['raw0'].split()))
        assert j==list(range(j[0],j[-1]+1))
        v=d.setdefault(k,{})
        assert x['r'] not in v
        v[x['r']]=str(j[0]) if len(j)==1 else f'{j[0]}--{j[-1]}'
    assert sum(map(len,d.values()))==52 and len(d)==37
    out=[]
    for kind in ['lines','contraction','pencil','fifth','sixth']:
        if out:out.append(r'\midrule')
        for (k,R,S,a),v in sorted(d.items()):
            if kind==k:
                out.append(f'{kind.title()} & {R} & {S} & '+r'\texttt{'+a+'} & '+v.get('2','---')+' & '+v.get('3','---')+r'\\')
    return '\n'.join(out)
