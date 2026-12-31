"""Exact modular and integer tests for the 36-site conditional reduction."""
import json,sys,itertools
from pathlib import Path
from collections import Counter
from itertools import combinations as ch
from math import isqrt
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home/'base'))
from check_plane import need,F,cost,coarse,bitcap
import check_edge

squares=json.load(open(home/"base/edge.json"))["rank21"]
q=10007
def gen(square,z):
    mat=[]
    for i,p in enumerate(square):
        for a,h in enumerate(p):
            r=[0]*24;r[2*a:2*a+2]=[1,z[i]];r[12+2*h:14+2*h]=[-1,-z[i]];mat.append(r[2:])
    piv=[]
    for j in range(22):
        s=len(piv);h=next((k for k in range(s,len(mat))if mat[k][j]%q),None)
        if h is not None:
            mat[h],mat[s]=mat[s],mat[h];piv.append(j)
            mat[s]=[x*pow(mat[s][j],-1,q)%q for x in mat[s]]
            for i in range(len(mat)):
                if i!=s:mat[i]=[(u-mat[i][j]*v)%q for u,v in zip(mat[i],mat[s])]
    if len(piv)!=21:return None
    h=next(j for j in range(22)if j not in piv)
    v=[0,0]+[(1 if j==h else -mat[piv.index(j)][h])%q for j in range(22)]
    return [[(v[2*a+1]-v[2*b+13])%q for a,b in enumerate(p)] for p in square]
def rank(A):
    A=list(A); k=0
    for j in range(len(A[0])):
        h=next((l for l in range(k,len(A)) if A[l][j]%q),None)
        if h is None:continue
        A[k],A[h]=A[h],A[k]
        A[k]=[x*pow(A[k][j],-1,q)%q for x in A[k]]
        for i in range(k+1,len(A)):A[i]=[(u-A[i][j]*v)%q for u,v in zip(A[i],A[k])]
        k+=1
    return k

def six():
    need(all(q%i for i in range(2,isqrt(q)+1)),'prime')
    eq=[u for u in range(1,17)if F(u)>=2*u]
    need(eq==[16] and F(16)==32,'six cutoff')
    need(all(a+F(a)+F((1<<e)-a) < F(1<<e)
             for e in (2,3,4) for a in range(1,1<<(e-1))),'cube')
    pairs=[]
    for R in range(5,9):
        need(6*R>2*(R+coarse(R,4)),'trace positivity')
        for S in range(6,R+coarse(R,4)+1):
            if 3*(9*R-cost(R,6,S))<(6*R-2*S)**2:continue
            if S-R>bitcap(6,2,9,R,S):continue
            pairs.append((R,S))
    need(pairs==[(8,18)] and 12**2==6*3*8,'six Gram')
    need((6*(4*36-9))%36!=0,'six integrality')
    print('six: cutoff tie',eq,'Gram survivors',pairs,'arithmetic obstruction')
    check_edge.need(json.loads(json.dumps(check_edge.check_layers()))==squares,'E6 representatives')
    nodes=[[0,1,13,37,101],[0,2,7,19,83],[0,17,23,43,57]]
    for square in squares:
        need(all(len({p[i] for i in U for p in triple})>3 for triple in ch(square,3) for U in ch(range(6),3)),'three-row connectivity')
        matrices=[gen(square,S)for S in nodes]
        for z,M in zip(nodes,matrices):need(M is not None,'rank of layer')
        counts=[rank(A)for A in zip(*matrices)]
        need(min(counts)>=2,'nonconstant displacement ratios')
        print('row difference ranks',counts)
    need(gen(squares[0],[0]*5) is None,'duplicate layer nodes')
    need(all(rank(A)==1 for A in zip(*([gen(squares[0],nodes[0])]*3))),'frozen second specialization')
    print('layer controls PASS')
def harmonic(m,j):
    # Two arbitrary distinct rows can be chosen to be the constant and slope vectors.
    z=[13,19,23,101,61,223,37,5,17][:m]
    cols=list(ch(range(m),j)); rows=list(ch(range(m),j-1))
    A=[[sum(w[i] for i in set(S)-set(T)) if set(T)<=set(S) else 0 for S in cols] for T in rows for w in ([1]*m,z)]
    piv=[]
    for l in range(len(cols)):
        s=len(piv)
        h=next((k for k in range(s,len(A))if A[k][l]%q),None)
        if h is None:continue
        A[h],A[s]=A[s],A[h];piv.append(l)
        A[s]=[x*pow(A[s][l],-1,q)%q for x in A[s]]
        for i in range(len(A)):
            if i!=s:A[i]=[(u-A[i][l]*v)%q for u,v in zip(A[i],A[s])]
    if len(cols)==len(piv):
        print('harmonic',m,j,'nullity 0');return 0,0
    need(len(cols)-len(piv)==1,'nullity one')
    l=next(i for i in range(len(cols)) if i not in piv)
    c={S:1 if j1==l else -A[piv.index(j1)][l]%q for j1,S in enumerate(cols)}
    D=[[c.get(tuple(sorted((*T,i))),0)for i in range(m)]for T in rows]
    print('harmonic',m,j,'one-dimensional specialization, flattening rank',rank(D))
    return 1,rank(D)
def tests():
    six()
    need(harmonic(5,2)==(1,3),'quadratic critical')
    need(harmonic(6,3)==(0,0),'cubic minimum')
    need(harmonic(7,3)==(1,5),'cubic critical')
    need(harmonic(8,4)==(0,0),'quartic minimum')
    need(harmonic(9,4)==(1,7),'quartic critical')
if __name__=='__main__':tests()
