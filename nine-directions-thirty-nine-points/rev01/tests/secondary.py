"""Replay public raw(39), substituting only the frequency oracle. Python 3.10+, g++."""
import hashlib, json, subprocess, sys, tempfile
from collections import Counter
from math import comb
from pathlib import Path

def check(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def main():
    base=Path(sys.argv[1]).resolve()
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(base/'tests'))
    import generate
    print('public arithmetic',hashlib.sha256(Path(generate.__file__).read_bytes()).hexdigest(),flush=True)
    original=generate.faces
    cases=set()
    def discover(*sig):
        cases.add(sig)
        return []
    generate.faces=discover
    stub=generate.raw(39)
    print('first pass observed signatures',len(cases),'five-face placeholder rows',len(stub['rows']),flush=True)
    order=sorted(cases)
    src=Path(__file__).resolve().with_name('face_cache.cpp')
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/'face_cache'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(src),'-o',str(exe)],check=True)
        args=''.join(' '.join(map(str,s))+'\n' for s in order)
        result=subprocess.run([str(exe)],input=args,capture_output=True,text=True,check=True)
    lines=iter(result.stdout.splitlines())
    freq={}
    counts=Counter()
    controls=0
    for sig in order:
        q,e,f,t=sig
        h=4 if t else 3 if f else 0
        w=comb(q,2)-comb(h,2)
        header=tuple(map(int,next(lines).split()))
        check(header[:4]==sig,'header')
        g,n=header[4:]
        check(g==comb(w,e-comb(h,2)),'wrong graph count')
        data=[tuple(map(int,next(lines).split())) for _ in range(n)]
        check(sorted(set(data))==data,'frequency order')
        for row in data:
            check(len(row)==q and sum(row)==q+2*e+3*f+4*t,'total incidence')
            check(min(row)>=1 and list(row)==sorted(row),'frequency shape')
        if g<=250 and q<=7 and e<=10:
            check(original(*sig)==data,'public subset disagreement')
            controls+=1
        freq[sig]=data
        counts[q]+=g
    check(next(lines,None) is None,'trailing output')
    print('fixed-largest-face graph trials by q',sorted(counts.items()))
    print('frequency tuples', sum(map(len,freq.values())),'direct public faces comparisons',controls,flush=True)
    generate.faces=lambda *sig:freq[sig]
    try:
        data=generate.raw(39)
    finally:
        generate.faces=original
    check(stub['stages']==data['stages'],'public stage change')
    rows=data['rows']
    out=json.dumps(rows,separators=(',',':')).encode()
    print('public stages',len(data['stages']),'public arithmetic + replacement graph oracle rows',len(rows))
    print('compact row JSON, no LF',hashlib.sha256(out).hexdigest())
    if len(sys.argv)>2:
        ref=json.loads(Path(sys.argv[2]).read_bytes())
        if isinstance(ref,dict):
            ref=ref['rows']
        want=json.loads(out)
        check(want==ref,'comparison mismatch')
        print('PASS exact ordered row equality')
        for label,bad in [('deletion',ref[:-1]),('retained size, replacement',ref[1:]+ref[1:2])]:
            check(want!=bad,'escaped control')
            print('control rejected',label)
    if len(sys.argv)>3:
        Path(sys.argv[3]).write_bytes(out)
    check(len(rows)==5105,'row count')

if __name__=='__main__':
    main()
