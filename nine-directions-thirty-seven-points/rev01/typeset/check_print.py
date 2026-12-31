"""Reconcile the bound PDF with its numerical index, sections and link destinations."""
import re,sys,csv
from pathlib import Path
import fitz

if not __debug__:
    raise RuntimeError('assertions required')
root=Path(__file__).resolve().parents[1]
pdf=Path(sys.argv[1]) if len(sys.argv)>1 else root/'D37_Rev01_Release_EN.pdf'
compact=lambda x: ''.join(x.split())
with fitz.open(pdf) as d:
    assert len(d)==112
    assert [n for k,t,n in d.get_toc() if k==1]==[1,3,5,12,14,16,20,23,26,28,29,31,47,55,69,83,99]
    assert [l['page']+1 for l in d[1].get_links()]==[3,5,14,16,26,28,29]
    urls=[l['uri'] for l in d[29].get_links()]
    expected=re.findall(r'\]\((https://[^)]+)\)',(root/'paper/Notes.md').read_text())
    assert len(expected)==10 and list(dict.fromkeys(urls))==expected,(urls,expected)
    assert d.metadata['author']=='Kotaro Tanzawa' and 'Independent Researcher, Japan' in d[0].get_text()
    assert all("Kotaro Tanzawa" in p.get_text() for p in d)
    print('PASS 112 pages, 11 sections, six appendices, 7 index targets and 9 reference URLs and the CC BY 4.0 link')
    for page in d:
        assert not any(s in page.get_text() for s in ['##','\ufffd','ROUTE_ROWS'])
        for l,t,r,b,*_ in page.get_text('words'):
            assert l>=0 and t>=0 and r<=page.rect.width and b<=page.rect.height,page.number+1
    with (root/'certificates/routes52.csv').open(newline='') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==52
    table=compact(d[14].get_text())
    groups={}
    ids=[]
    for r in rows:
        key=(r['route'].title(),r['R'],r['S'],r['a'])
        u=list(map(int,r['raw0'].split()))
        assert u==list(range(u[0],u[-1]+1))
        ids+=u
        a=groups.setdefault(key,['—','—'])
        j=int(r['r'])-2
        assert j in [0,1] and a[j]=='—'
        a[j]=str(u[0]) if len(u)==1 else str(u[0])+'–'+str(u[-1])
    assert len(ids)==len(set(ids))==91 and len(groups)==37
    for key,arr in groups.items():
        needle=compact(''.join([*key,*arr]))
        assert table.count(needle)==1,needle
    print('PASS all 37 printed rows, 52 tags and 91 distinct indices on PDF page 15')
    s=compact(d[23].get_text())
    assert s.index('1+4+6=11>10')<s.index('h=7alone')<s.index('1+4+5=10')
    assert '5062108861' in compact(d[26].get_text())
    print('PASS page 24 load branches, page 27 exponent and all page bounds')
