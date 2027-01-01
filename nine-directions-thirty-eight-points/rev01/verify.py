"""Integrity and crosswalk checks. Execute in place with Python -B."""
from pathlib import Path
import hashlib,zipfile,json,csv,re,sys,subprocess
from io import StringIO
root=Path(__file__).resolve().parent
def check(b,s):
    if not b:raise ValueError(s)
def hash256(b):return hashlib.sha256(b).hexdigest()
def get(p):return (root/p).read_bytes()
def table(p):return list(csv.DictReader(StringIO(get(p).decode('utf8'))))
def main():
    check(not any(p.is_symlink() for p in root.rglob('*')),'links')
    files=sorted(p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file())
    lines=[s.split('  ',1) for s in get('SHA256SUMS').decode().splitlines()]
    check([p for h,p in lines]==[p for p in files if p!='SHA256SUMS'],'manifest')
    for h,p in lines:check(h==hash256(get(p)),p)
    index=table('FILES.csv')
    check([v['path'] for v in index]==[p for _,p in lines if p!='FILES.csv'],'file map')
    for v in index:
        b=get(v['path'])
        check(all(v.values()) and len(b)==int(v['bytes']) and hash256(b)==v['sha256'],v['path'])
    print('PASS file inventory',len(index),'hashes',len(lines))
    arc='reference/D37_Rev01_Release.zip'
    check(len(get(arc))==2367800 and hash256(get(arc))=='072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a','D37 version')
    parent=table('reference/D37_Members.csv')
    with zipfile.ZipFile(root/arc) as z:
        prefix='D37_Rev01_Release/'
        check(len(parent)==len(z.namelist())==94 and z.testzip() is None,'D37 CRC')
        check(sorted(prefix+t['path'] for t in parent)==sorted(z.namelist()),'D37 map')
        for t in parent:
            b=z.read(prefix+t['path'])
            check(len(b)==int(t['bytes']) and hash256(b)==t['sha256'] and t['license'] and t['role'],t['path'])
        check(z.read(prefix+'SHA256SUMS')==get('reference/GitHub_SHA256SUMS'),'parent manifest')
    print('PASS D37 Rev01 CRC and member index',len(parent))
    compact=get('data/rows38.json')
    check(hash256(compact)=='4e043780ad3abcf953599d90abca0c0515d38a08770f305c82a4e48ad24ee8f3','raw data')
    check(json.dumps(json.loads(get('data/raw.json')),separators=(',',':')).encode()==compact,'serialization')
    dep=table('D38_01_Dependencies.csv')
    ids={r['ID'] for r in dep}
    check(len(ids)==len(dep)==20,'dependency IDs')
    check({t['proof_id'] for t in table('data/readings1452.csv')}<=ids,'proof references')
    text=get('proof/Fifth_EN.md').decode().split('## F2.')[0]
    words=set(re.findall(r'(?<!\d)[1-5]{9}(?!\d)',text))
    expected={v['ranks'].replace(' ','') for v in table('data/ledger1441.csv') if v['final'] in ('F10','F11') or (v['R']=='10' and v['final']=='L3')}
    check(len(words)==21 and words==expected,'fifth-moment list')
    print('PASS 20 dependencies, 21 rank words, compact array')
    subprocess.run([sys.executable,'-B',root/'check/readings.py'],check=True)
if __name__=='__main__':main()
