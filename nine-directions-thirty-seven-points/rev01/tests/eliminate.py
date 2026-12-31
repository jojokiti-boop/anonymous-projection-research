"""Deductions checked on each arithmetic row. Ordinary mathematical rules appear in the accompanying paper."""
import sys,json
from math import isqrt
from collections import Counter
from itertools import combinations as choose
from fractions import Fraction as F
from functools import cache
from generate import HERE,generate,require,save,weight,fits
@cache
def minbudget(k):
    if k<=0:return 0
    # k <= sigma1+sigma2+sigma5+sigma6. Remove a suffix of ones.
    return min(9+minbudget(k-4),8+minbudget(k-3),5+minbudget(k-2),4+minbudget(k-1))
def permitted(l,u):
    if l==6:return u[0]>=3
    if l==5:return u[0]>=2 and u[4]>=3
    if l==4:return u[0]>=1 and u[1]>=2 and u[7]>=3 and (u[0]>=2 or u[5]>=3)
    if l==3:
        if u[0]==0 and u[1]<2:return False
        if u[2]<2 and u[5]<3:return False
    if l==2 and u[1]==0:return False
    return True
@cache
def stress(R,a,e,b):
    S=sum(a)
    d=S-2*R+1
    require(d>=1,'positive dimension')
    def sorted_bounds(prefix):
        j=len(prefix)
        if j==9:
            yield prefix
        else:
            for x in range(prefix[-1] if prefix else 0,a[j]):
                yield from sorted_bounds((*prefix,x))
    count=Counter();first=None
    for l in range(min(6,d)+1):
        k=d-l
        required=max(minbudget(k),5 if k>0 else 0)
        if 2*(S-9-required)<3*(2*e-b):continue
        for rho in sorted_bounds(()):
            if sum(rho[:3]+rho[4:7])<2*e-b:continue
            if sum(rho)>S-9-required:continue
            if permitted(l,rho):
                count[l]+=1
                if first is None:first=(l,rho)
    return tuple(sorted(count.items())),first
def scalar(n,R,S):
    T=9*R-2*S
    c=F(T,9*(n-9))
    E=R-T*c
    L=n*(F(R,n)-F(n-9,n)*c)*(F(R,n)+F(9,n)*c)
    U=L-E
    D=U*U-n*E*c*c
    return [str(x) for x in (c,E,L,U,D)],U>0 and D>0
def resolve(tag):
    # Unpack the extra bit. At R>=10 all extra bit rows after merging have b=0.
    r,R,S,a,(q,e,f,t,g,b),x=tag
    require(g==0 and q>=9-r,'degree')
    if R<=9:
        return [('low',)]
    if q==9-r:return [(e,f,t,b,0)]
    require(q==7 and r==3 and x[0]>b,'extra bit is not auxiliary')
    cap=a[:3]+a[4:7]
    options=set()
    for i,j in choose(range(q),2):  # frequency of high bit i at most frequency j
        y=sorted([h for k,h in enumerate(x) if k not in (i,j)]+[x[i]+x[j]])
        if not fits(y,cap,b):continue
        require(b==0 and t==0,'high bit slack')
        if x[i]==1:options.add((e+1,f,0,1,1))
        else:
            require(x[i]==x[j]==2 and f==1 and R in (14,15) and cap[-1]==4,
                    'repeated mixed derivative')
            options.add((e,f+1,0,2,2))
    return sorted(options)
def decide(n,tag,info):
    r,R,S,a,profile,x=tag
    if R<=9:return 'low',None
    e,f,t,b,h=info
    if r==2:
        if t:
            require(t==1 and b<=1 and min(a)+b<8,'fourth support')
            return 'quartic',None
        require(b==0,'rank-two slack')
        if f==1:
            H=sum(z>=4 for z in a)
            if H<7:return 'short cubic',None
            require(sum(z>4 for z in a)<=1 and e>3,'bipartite support')
            return 'tripartition',None
        if f==2:
            require(sum(z>=6 for z in a)<=2,'line count')
            return 'two cubics',None
        if f:
            require(max(a)<=7 and 3*f>14,'triangle degrees')
            return 'three-axis cap',None
        require(e<=4 and R-1-(9-r)<=4,'first codimension')
        return 'moment',scalar(n,R,S)
    evidence=stress(R,a,e,b)
    if not evidence[0]:return 'skew',None
    if f:
        if h==2:
            require(f==2 and b==2 and S<36,'repeated mixed')
            return 'repeated quadratic factor',evidence
        require(f==1 and b==1 and t==0 and sum(i>=3 for i in a)<8,
                'short scalar cubic')
        return 'short cubic',evidence
    require(t==0 and e<=4 and R-1-(9-r)<=4,'first codimension')
    if R==10 and S==21:
        # A skew pencil is forced. Use the two-pencil exclusion for at least six lows.
        require(all(l==2 for l,_ in evidence[0]),'skew pencil')
        if a[5]<=2 and (a[0]==1 or a[6]<=2):return 'skew pencil',evidence
    return 'moment',scalar(n,R,S)
def modular(z,d,p):
    # Independent sparse elimination of the two contraction constraints
    n=len(z)
    T=list(choose(range(n),d-1))
    indices={g:i for i,g in enumerate(choose(range(n),d))}
    def echelon(rows):
        basis={}
        for w in rows:
            w={i:a%p for i,a in w.items() if a%p}
            while w:
                h=min(w)
                if h not in basis:
                    u=pow(w[h],-1,p)
                    basis[h]={i:a*u%p for i,a in w.items()}
                    break
                for j,a in basis[h].items():
                    if j==h:continue
                    v=(w.get(j,0)-a*w[h])%p
                    if v:w[j]=v
                    else:w.pop(j,None)
                del w[h]
        return basis
    rows=[{indices[tuple(sorted(t+(i,)))]:v[i] for i in range(n) if i not in t}
          for v in ([1]*n,z) for t in T]
    B=echelon(rows)
    free=set(indices.values())-set(B)
    if len(free)!=1:return len(free),0
    u={free.pop():1}
    for i in sorted(B,reverse=True):u[i]=-sum(x*u[j] for j,x in B[i].items() if j!=i)%p
    require(all(sum(a*u[j] for j,a in row.items())%p==0 for row in rows),'kernel')
    C=[{i:u[indices[tuple(sorted(t+(i,)))]] for i in range(n) if i not in t} for t in T]
    return 1,len(echelon(C))
def tests():
    p=1009
    require(all(p%j for j in range(2,isqrt(p)+1)),'prime')
    z=[2,3,8,19,27,39,43,58,87]
    for n,d,expect in [(6,3,(0,0)),(7,3,(1,5)),(8,4,(0,0))]:
        t=modular(z[:n],d,p)
        print('contraction check n,d,nullity,rank',n,d,*t)
        require(t==expect,'contraction rank')
    require(modular([1]*6,3,p)[0]>0,'coincident specialization negative control')
    cases=[(h,d) for h in range(1,5) for d in range(h+1)
           if 2*(h+d+weight(h+d))>=7*h+2*d]
    require(cases==[(4,4)],'pencils')
    print('matrix pencil survivors before node ranks',cases)
    print('minimum kernel budget k=0..24',[minbudget(k) for k in range(25)])
    require(minbudget(5)==13,'five-kernel budget')
    require(not scalar(37,10,21)[1] and scalar(37,11,24)[1] and scalar(37,12,27)[1],
            'scalar controls')
    require(stress(10,(2,)*6+(3,)*3,3,1)[0] and
            not stress(15,(4,)*8+(5,),6,2)[0],'skew controls')
    require(not fits((4,8,8,8,8,8),(6,6,7,8,8,8),1) and
                fits((4,8,8,8,8,8),(6,6,7,8,8,8),3),'merged cap controls')
    print('coincident rows, weakened caps, skew and scalar controls PASS')
def reduce(n,rows,write):
    book=[];tally=Counter();rem=set();scalars=set();ranks=set()
    for j,row in enumerate(rows):
        options=resolve(row)
        if not options:
            tally['no possible bit merger']+=1;book.append([j,None,'no possible bit merger'])
        for opt in options:
            rule,detail=decide(n,row,opt);tally[rule]+=1
            r,R,S,a=row[:4]
            book.append([j,opt,rule,detail])
            if rule=='low' or rule=='moment':
                ranks.add((r,R,S,''.join(map(str,a))))
                if rule=='moment':scalars.add((R,S,*detail[0],detail[1]))
                if rule=='low' or not detail[1]:rem.add((r,R,S,''.join(map(str,a))))
    print(n,'proof counts',dict(sorted(tally.items())))
    print(n,'rank lengths before scalar',sorted(Counter(v[:3] for v in ranks).items()))
    for row in sorted(scalars):print('scalar R S c E L U D excluded',*row)
    print(n,'remaining at R>=10',[v for v in sorted(rem) if v[1]>=10])
    save({'rules':book,'including_moment':sorted(ranks),'remaining':sorted(rem)},HERE/f'decisions{n}.json',write)
def run(write=False,quick=False):
    tests()
    if quick:
        # Fast path. The full check regenerates the inputs first.
        cases=[(n,[tuple((r,R,S,tuple(a),tuple(profile),tuple(x))) for r,R,S,a,profile,x in
                         json.loads((HERE/f'rows{n}.json').read_text())['rows']]) for n in (36,37)]
    else:cases=generate(write)
    for n,rows in cases:reduce(n,rows,write)
if __name__=='__main__':run('--write' in sys.argv,'--quick' in sys.argv)
