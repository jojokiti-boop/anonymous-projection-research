"""Read and check fixed tables. No branch generation and no theorem certification."""
from collections import Counter
from pathlib import Path
from io import BytesIO
from zipfile import ZipFile
from hashlib import sha256,sha1
from difflib import unified_diff
import csv,json
if not __debug__:raise SystemExit('enable assertions')
root=Path(__file__).resolve().parents[1]
commit='0152fb12ddeac7b736f135646bade5ce333bac7f'
prefix='corrections/nine-directions-d37-d38-s4/v1.0/'
path='inherited/core06/plane/stress/stress.tex'
def digest(b):return sha256(b).hexdigest()
def table(n):
    with (root/n).open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
def archive(b,expect):
    assert digest(b)==expect
    with ZipFile(BytesIO(b)) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        d={n.split('/',1)[1]:z.read(n) for n in z.namelist()}
    manifest=d['SHA256SUMS'].decode().splitlines()
    assert len(manifest)==len(d)-1 and {s[66:]:s[:64] for s in manifest}=={k:digest(v) for k,v in d.items() if k!='SHA256SUMS'}
    return d
def reject(reason,test):
    try:test()
    except (ValueError,AssertionError):print('REJECT',reason)
    else:raise AssertionError(reason)
def source():
    b=archive((root/'reference/D38_Rev01_Release.zip').read_bytes(),'b15e1a6348fb2bc7070f41bfb40486fbfadb2c0f89ffaea49a5ae133013d4e45')
    d=archive(b['reference/D37_Rev01_Release.zip'],'072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a')
    g=archive((root/'reference/D37_D38_S4_Corrigendum_Release.zip').read_bytes(),'8eb30189f70e04e9ce298681f2592bf4fa1fa7f05e8207a16ad2e9dc080ee8e7')
    rows=table('reference/GitHub11.csv')
    assert len(rows)==len(g)==11 and {x['path'] for x in rows}=={prefix+n for n in g}
    for x in rows:
        v=g[x['path'][len(prefix):]]
        assert x['commit']==commit and len(v)==int(x['bytes']) and digest(v)==x['sha256']
        assert sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()==x['git_blob']
    print('D37 in D38 intact, 11 local files against recorded Git blobs at',commit)
    def replace(src,end=96):
        lines=src.decode().splitlines(True)
        assert 'Their ranks are all four' in lines[92] and 'third-order cases' in lines[95]
        body=g['Repair.tex']
        assert digest(body)=='1654e22555c3c25fb3d599bd4aa0ca8bb658736c45e0d5fb1e517b53eb8d3ecc'
        out=lines[:92]+body.decode().splitlines(True)+lines[end:]
        assert ''.join(unified_diff(lines,out,'a/'+path,'b/'+path)).encode()==g['S4.patch']
        r=''.join(out).encode()
        assert r.count(body)==1 and digest(r)=='2f2765051d3f44264d1cdfce00c1353ea3f7548c1e9d296426fac97f2f4ad2be'
        return r
    raw=d[path];fixed=replace(raw)
    print('H1 in memory only, lines 93-96, source',digest(raw),'target',digest(fixed))
    reject('second application',lambda:replace(fixed))
    reject('single-line substitution',lambda:replace(raw,93))
def classify(x):
    if x['r']!='3':return ('NA',)*6
    R,S=int(x['R']),int(x['S']);a=list(map(int,x['ranks'].split()))
    assert a==sorted(a) and len(a)==9 and sum(a)==S
    J=a[0]+a[1]+a[4]
    d=S-2*R+1;u=J-3
    delta=S-3*R+6
    assert -2*delta==3*(u-d)+(S-3*J)
    assert (S==3*J)==(len(set(a))==1)
    tag='above' if delta>0 else 'below' if delta<0 else 'guard' if a[0]==a[-1] else 'unequal'
    if tag in ('above','unequal'):assert d>u
    return tag,d,u,d-u,delta,int(a[0]==a[-1])
def tally(reads,proofs):
    assert len(reads)==len({(x['raw0'],x['reading1']) for x in reads})==5157
    assert len({x['raw0'] for x in reads})==5105 and len({x['rule'] for x in reads})==31
    assert len(proofs)==5105
    counter=Counter();tally=Counter();uniform=Counter();guards=[];D=[];L=[];coarse=set();bad=set()
    for x in reads:
        i=int(x['raw0']);key=(i,int(x['reading1']))
        r,R,S,a,p,f=proofs[i];q=x['rule']
        assert [r,R,S,R+r-10]==list(map(int,(x['r'],x['R'],x['S'],x['codim_upper'])))
        assert a==list(map(int,x['ranks'].split()))
        counter[q]+=1
        if q in ('I12','F12'):
            assert (r,R,S,p)==(2,12,27,[7,4,0,0,0,0])
            assert (q=='I12')==(a==[3]*9)==(232<=i<=235)
            assert key[1]==1
            D.append(i)
            if q=='F12':L.append(i)
        if i in (174,202):assert q=='C-short'
        if r!=3:continue
        tag,d,u,gap,delta,equal=classify(x)
        if equal:uniform[tag]+=1
        if tag=='guard':
            assert d==u and q=='K-skew'
            guards.append(i)
        if tag in ('above','unequal'):
            assert q=='K-three'
            coarse.add(key)
        if gap>0:
            bad.add(key)
            tally[tag,q]+=1
            assert (q=='K-three')==(R>=11 or (R,S)==(10,22))
        if q=='K-three':assert gap>0
    assert D==list(range(175,202))+list(range(203,236)) and L==D[:-4]
    assert [counter[k] for k in ('F10','F11','F12','I12')]==[124,55,56,4]
    assert coarse<bad and (len(coarse),len(bad))==(315,1419)
    assert guards==[4648,4902,4903,4904] and uniform=={'below':39,'guard':4,'above':6}
    assert tally=={('above','K-three'):206,('unequal','K-three'):109,
                   ('below','K-three'):1061,('below','L3'):21,('below','N19'):6,('below','F10'):16}
    return D,L,tally,uniform,guards
if __name__=='__main__':
    source()
    x=table('data/readings5157.csv')
    p=json.loads((root/'data/rows39.json').read_bytes())
    D,L,tally0,uniform,guards=tally(x,p)
    print('5157 assignments, 5105 keys, 31 exits. D1-D3',len(D),'L1',len(L),'I12',D[-4:])
    print('Full F conclusion 124+55+56=235. A3 auxiliary only, no assigned exit.')
    print('Uniform by sum test',sorted(uniform.items()),'K-skew guards',guards)
    print('d>u by sum and assignment',sorted(tally0.items()))
    print('315 within 1376 within 1419. Overlaps L3=21 N19=6 F10=16. No reassignment.')
    for i,q in [(4648,'K-three'),(2551,'K-three'),(232,'F12'),(175,'I12'),(174,'F12')]:
        j=next(k for k,r in enumerate(x) if int(r['raw0'])==i)
        t=x.copy();t[j]=dict(x[j],rule=q)
        reject('reassign '+str(i)+' to '+q,lambda:tally(t,p))
    print('PASS scope and counts only')
