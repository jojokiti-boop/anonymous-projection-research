"""Exact local certificates for the extra rank deficit in section 23."""
from itertools import permutations,product,combinations
from fractions import Fraction as Q
import json
from pathlib import Path
def det(M):
    n=len(M)
    if not n:return 1
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]]) for i,v in enumerate(M[0]) if v)
def rank(M):
    a=[[Q(x) for x in row] for row in M]
    t=0
    for j in range(len(a[0])):
        if not any(row[j] for row in a[t:]):continue
        i=next(i for i in range(t,len(a)) if a[i][j])
        a[t],a[i]=a[i],a[t]
        c=a[t][j];a[t]=[x/c for x in a[t]]
        for i in range(len(a)):
            if i!=t:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[t])]
        t+=1
    return t
def edge(u,v,t,power=1,first=1):
    return [((j==u)-(j==v))*t**q for j in range(first,4) for q in range(power+1)]
groups=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
def star(K):
    return [edge(u,v,i) for i,pairs in enumerate(K) for u,v in pairs]
def main():
    assert __debug__
    mat=star(groups)
    assert len(mat)==6 and det(mat)!=0 and rank(mat)==6
    print("K4 determinant",det(mat),"matrix",mat)
    repeated=[]
    for mask in product(range(2),repeat=3):
        # 1 = both opposite pairs have the same row index.
        index={}
        for i,pairs in enumerate(groups):
            for j,e in enumerate(pairs):index[e]=(i,0 if mask[i] else j)
        for p,q in combinations(index,2):
            assert (not set(p)&set(q)) or index[p]!=index[q]
        assert all(index[p][0]==i for i,pairs in enumerate(groups) for p in pairs)
        specialized=[edge(*e,z[0]) for e,z in index.items()]
        assert det(specialized)==det(mat)
        repeated.append([list(mask),det(specialized)])
    print('All opposite-pair identification patterns',repeated)
    # Triangle determinant after extracting d and binomial(d,2).
    M=[[1,-t,t*t] for t in range(3)]
    assert abs(det(M))==2
    print('Triangle normalized determinant',det(M))
    # Full saturation despite mere distinctness, without independence.
    f=[(0,0),(0,1),(Q(-1,2),Q(1,2)),(2,-1)]
    rows=[]
    for u,v in combinations(range(4),2):
        t=Q(f[v][0]-f[u][0],f[u][1]-f[v][1])
        rows.append((u,v,t))
    assert len(set(t for _,_,t in rows))==5
    for (i,j,t),(u,v,s) in combinations(rows,2):
        assert t!=s or {i,j}.isdisjoint([u,v])
    R1=[edge(i,j,t,1,0) for i,j,t in rows]
    R4=[edge(i,j,t,4,0) for i,j,t in rows]
    omitted=next(j for j,r in enumerate(rows) if r[2]==Q(5,3))
    assert rank(R1)==rank(R1[:omitted]+R1[omitted+1:])==5 and rank(R4)==6
    print("Dependent distinct nodes",rows,"truncated rank",rank(R1),"full rank",rank(R4))
    bad=star([[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]])
    assert det(bad)==0
    print("Negative control, collapsed determinant",det(bad))
    # Enumerate all simple graphs through six labels. Excluding the indicated
    # clique, check sharp edge counts and retain the first extremizer.
    stats=[]
    for n in range(2,7):
        E=list(combinations(range(n),2))
        for r in [2,3]:
            forbid=[sum(1<<E.index(e) for e in combinations(c,2)) for c in combinations(range(n),r+1)]
            best=max((b.bit_count(),-b) for b in range(1<<len(E)) if not any((b&f)==f for f in forbid))
            assert best[0]==(r-1)*n*n//(2*r)
            stats.append([n,r,best[0],-best[1]])
    print('Graph tests [n,r,maximum,mask]',stats)
    obj=dict(K4=mat,determinant=det(mat),identifications=repeated,triangle=M,triangleDet=det(M),
             counterexample=[[i,j,str(t)] for i,j,t in rows],ranks=[rank(R1),rank(R4)],graphs=stats)
    (Path(__file__).resolve().parents[1]/"certificates/rigidity.json").write_text(json.dumps(obj,indent=1)+'\n')
    print("PASS")
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    main()
