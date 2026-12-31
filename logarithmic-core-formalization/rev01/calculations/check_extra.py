"""Independent monotone bracket verification, including two-sided two-term comparison."""
import json
from verify import check_band,small_case,require,Reject,DEFAULT,no_duplicates
from fractions import Fraction as Q
def validate(k,rows,small):
    start=2*k if k==2 else 4*k-1
    for row in small:
        m,N,typ,wit=row
        small_case(k,N,row)
        if m<start:require(typ=='negative','smaller candidate')
    require(rows!=[],'empty run')
    for j,(m,v,l,e,rec) in enumerate(rows):
        require(m==start+j and v%2==0 and e in (16,32,64,96,160),'order')
        a,b=Q(l,1<<e),Q(l+1,1<<e)
        d=k-1
        derivative=lambda t:d*(1+t**k)-m*t*(1+t**d)
        require(0<a<b<1 and derivative(a)>0>=derivative(b),'derivative')
        # Verify both comparisons as rational inequalities without kth-root extraction.
        bot=1+a**k
        num,den=bot.numerator**m,bot.denominator**m
        for t,J,lo in [(a,v,True),(b,v+2,False)]:
            h=1+t**d
            check=(h.numerator**k * den << m) >= (J*h.denominator)**k * num
            require(check==lo,'two term bracket')
        N=max(2 if k==2 else 16,v+2)
        require(N**k>2**m,'lower edge')
        yes=False
        if N**k>2**(m+1):require(rec is None,'empty band')
        elif N<16:
            require(rec=='small' and small[N//2-1][:3]==[m,N,'negative'],'small')
        else:
            require(rec[:2]==[m,N],'wrong candidate')
            check_band(k,rec)
            yes=rec[2]!=0
        require(yes==(j==len(rows)-1),'wrong end')
    return m,N//2
if __name__=='__main__':
    data=json.loads(DEFAULT.with_name("extra.json").read_text(),object_pairs_hook=no_duplicates)
    small=json.loads(DEFAULT.read_text())['search']
    require(set(data)==set(map(str,range(2,7))),'coverage')
    for sk,rows in data.items():
        print('k',sk,'rows',len(rows),'first (m,n)',validate(int(sk),rows,small[sk]['small']))
    for mod in ('shift','omit','flip'):
        rows=[r.copy() for r in data['2']]
        if mod=='shift':rows[0][1]+=2
        if mod=='omit':rows.pop(0)
        if mod=='flip':rows[-1][-1]=rows[-1][-1][:];rows[-1][-1][2]=0
        try:validate(2,rows,small['2']['small'])
        except Reject as ex:print('REJECT',mod,ex)
        else:raise AssertionError(mod)
    print("PASS")
