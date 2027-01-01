"""Arithmetic side checks for the ordinary proof. Python 3.10+."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import json,csv
D=Path(__file__).resolve().parents[1]/'data'
def need(b,why):
    if not b:raise ValueError(why)
def L(u):return sum(1+int(i).bit_count() for i in range(u))
def small():
    for u in range(1,77):
        need(2*(L(u)-u)<7*u,'rank')
        for a in range(u+1):
            need(L(u)>=L(a)+L(u-a)+min(a,u-a),'split')
    def tight(n):
        for q in range(1,n):
            edges=list(combinations(range(q),2))
            # n<8, so no triangle face can occur.
            for f in combinations(edges,n-q-1):
                f0=sorted(1+sum(i in pair for pair in f) for i in range(q))
                if n+sum(f0)==L(n):yield tuple(f0)
    for n,shape in [(4,(2,2)),(6,(2,2,3)),(7,(3,3,3))]:
        need(set(tight(n))=={shape},'tight faces')
    def matrix(h,d,m,s):
        # At a node of local rank k, cost is ceil(k/2) and drop h-k.
        allowed=m*h-2*d
        W={0:0}
        for _ in range(s):
            new={}
            for loss,w in W.items():
                for k in range(h+1):
                    z=loss+h-k
                    if z<=allowed:new[z]=min(new.get(z,999),w+(k+1)//2)
            W=new
        return min(W.values())
    for h in range(1,6):
        for d in range(h+1):
            ok=matrix(h,d,2,9)<=L(h+d)
            need(ok==((h,d)==(4,4)),'fourth normal cost')
    for h in range(1,4):
        for d in range(3*h//2+1):
            need(matrix(h,d,3,9)>(7 if h+d==4 else L(h+d)) or (h,d)==(2,3),'fifth small')
    for h in range(1,5):
        for d in range(h+1):
            # rank four covers an extra node in its own support when the divisor serves it
            cost=matrix(h,d,2,8)+(h==4)
            if h==4:cost=min(cost,matrix(h,d,2,9))
            need(cost>{4:7,7:15}.get(h+d,L(h+d)) or h==d==4,'fixed divisor')
    print('PASS split, tight bit frequencies and normal matrix budgets')
def example():
    data=json.loads((D/'rows39.json').read_bytes())
    need([i for i,t in enumerate(data) if t[:4]==[2,12,27,[3]*9]]==list(range(232,236)),'I12')
    need(all(t[4]==[7,4,0,0,0,0] for t in data[232:236]),'I12 signatures')
    # Integer specializations are illustrations of the two polynomial identities.
    for z in [list(range(9)),[2,5,6,9,13,22,34,41,56]]:
        A=[]
        for i in range(0,9,3):
            x,y,w=z[i:i+3];a=(y-w,w-x,x-y)
            need(all(a) and sum(a)==0 and sum(t*u for t,u in zip(z[i:i+3],a))==0,'identity')
            A.extend(a)
        triples=[(i,j,k) for i,j,k in combinations(range(9),3) if i//3<j//3<k//3]
        need(len(triples)==27 and all(A[i]*A[j]*A[k] for i,j,k in triples),'support')
        for triple in triples:
            cost=Counter(triple)
            for e in combinations(triple,2):cost.update(e)
            cost.update(triple)
            need(all(c<=4 for c in cost.values()) and sum(max(c-3,0)for c in cost.values())==3,'combined loss')
    print('PASS abstract cubic: separate row budgets pass, combined excess 3 > 1')
def sample():
    # Verify the raw split and its density conditions, without importing section checks.
    with (D/'readings5157.csv').open()as f: B=list(csv.DictReader(f))
    exact=Counter((x['rule'],int(x['R']),int(x['S'])) for x in B)
    need(sum(k for (w,R,S),k in exact.items() if w.startswith('G') or w=='K-scalar')==205,'small codim')
    for v in B:
        name=v['rule'];R,S,a=int(v['R']),int(v['S']),list(map(int,v['ranks'].split()))
        if name.startswith('G') or name=='K-scalar':need(int(v['codim_upper'])<=5,'normal scope')
        if name in ('F10','F11'):need(int(v['codim_upper'])<=3 and a[0]<=2,'small scope')
    print('PASS 205 codimension-based fourth moment decisions, F10/F11 guards')
if __name__=='__main__':small();example();sample()
