#!/usr/bin/env python3
"""8D21 cycle bounds and matrix certificates, standard library only.
Usage python3 -E -B code/cycles.py [--emit] from the extracted directory.
No floating-point data enters a bound or certificate check. The 21-label test
with Householder reflections concerns a one-partition relaxation only.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from io import StringIO
from pathlib import Path
from csv import writer
import sys

def check(t,msg):
    if not t: raise AssertionError(msg)

def emit(name,header,data):
    f=StringIO()
    w=writer(f,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(data)
    out=Path(__file__).resolve().parents[1]/'data'/(name+'.csv')
    if sys.argv[1:]==['--emit']:out.write_bytes(f.getvalue().encode('ascii'))
    check(out.read_bytes()==f.getvalue().encode('ascii'),name+' mismatch')
    print('PASS',out.name,len(data),'data rows')

def types(n,low=2):
    if not n:yield ()
    for j in range(low,n+1):
        for rest in types(n-j,j):
            yield (j,)+rest

def root_less(c,d,u):
    return u>c and (u-c)**2>d

def cycle_table():
    parts=list(types(21))
    a=[1]+[0]*21
    for i in range(2,22):
        for j in range(i,22):a[j]+=a[j-i]
    check(len(parts)==len(set(parts))==a[21],"coverage")
    out=[];count=Counter(); summaries=[]
    for sizes in sorted(parts,key=lambda s:(len(s),s)):
        k=len(sizes);m=sizes.count(2);C=3*k-m;D=168-14*k+4*m
        check(m>=3*k-21 and D>0,"sizes")
        row=[' '.join(map(str,sizes)),k,m,C,D]
        for defect in (0,1):
            A=21-k-defect
            bsq=Q(A,4*D)
            check(Q(1,36)<bsq<Q(1,16),"interior optimum")
            # Verify each affine maximum at the exact minimizer by checking
            # both endpoints of the entire piece [1/6,1/4].
            for s in set(sizes):
                j=min(3,s)
                for t in range(s+1):
                    for den in (4,6):
                        check(j*(den+1-j)>=t*(den+1-t),"wrong support piece")
            js=[min(3,s) for s in sizes]
            check(sum(js)==C and 8*(21-k)-sum(j*(j-1) for j in js)==D,"piece")
            check(4*D*bsq==A,"stationarity")
            check(A*D==4*D*D*bsq,"minimum c+sqrt(A D)")
            row.extend([bsq,A*D])
            for goal in (52,50,48):
                hit=root_less(C,A*D,goal)
                count[defect,goal]+=int(hit)
                row.append(int(hit))
        check(root_less(C, (21-k)*D,52) == (k>=8 or (k==7 and m>=3)), "strict full 52")
        check(root_less(C, (21-k)*D,50) == (k>=9), "strict full 50")
        check(root_less(C, (21-k)*D,48) == (k>=10), "strict full 48")
        out.append(row)
    for k in range(1,11):
        m=max(0,3*k-21)
        group=[r for r in out if r[1]==k]
        check(min(r[2] for r in group)==m,"min twos")
        # Each step m -> m+1 decreases the optimized bound because
        # 4 A < D and sqrt(A(D+4))-sqrt(AD) < 2sqrt(A/D).
        check(4*(21-k)<168-14*k+4*m,"monotonicity in m")
        C=3*k-m
        D=168-14*k+4*m
        summaries.append([k,len(group),m,C,(21-k)*D,(20-k)*D])
    print("PASS optimized bounds. For targets 52,50,48 the strict type counts are")
    for defect in (0,1):print(("full","opposite signs")[defect],*[count[defect,t] for t in (52,50,48)])
    emit('cycles','parts k twos C D full_beta_sq full_radicand full_lt52 full_lt50 full_lt48 split_beta_sq split_radicand split_lt52 split_lt50 split_lt48',out)
    emit('cycles_max','k types min_twos C full_radicand split_radicand',summaries)

# All permutations are stored as the column index of the 1 in each row.
def matrix(v):
    check(sorted(v)==list(range(len(v))),"permutation")
    return [[int(x==j) for j in range(len(v))] for x in v]
def transpose(M):
    return list(map(list,zip(*M)))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def mv(M,x):
    return [dot(row,x) for row in M]
def mul(M,N):
    T=transpose(N)
    return [[dot(row,col) for col in T] for row in M]
def sub(M,N):
    return [[a-b for a,b in zip(x,y)] for x,y in zip(M,N)]
def dyad(v):
    return [[Q(a*b,dot(v,v)) for b in v] for a in v]
def rank(M):
    B=[list(map(Q,row)) for row in M]
    n=0
    for col in range(len(B[0])):
        j=next((i for i in range(n,len(B)) if B[i][col]),None)
        if j is None:continue
        B[n],B[j]=B[j],B[n]
        for i in range(n+1,len(B)):
            if B[i][col]:
                f=B[i][col]/B[n][col]
                B[i]=[v-f*w for v,w in zip(B[i],B[n])]
        n+=1
    return n
def support(perms):
    mats=list(map(matrix,perms))
    n=len(perms[0])
    M=[[sum(A[i][j] for A in mats) for j in range(n)] for i in range(n)]
    check(max(map(max,M))==1 and len(perms)==8 and n==21,"disjoint support")
    return M
def inner(M,N):
    return sum(dot(row,col) for row,col in zip(M,N))

def sharp_signs():
    I=matrix(range(21))
    # Three cycles. Six outsiders swap the first two blocks.
    sizes=(6,6,9)
    def shift(j,swap=False):
        return [(6-g if swap else g)+(x+j)%6 for g in (0,6) for x in range(6)]+[12+(x+j+int(swap)*2)%9 for x in range(9)]
    perms=[shift(0),shift(1)]+[shift(j,True) for j in range(6)]
    M=support(perms)
    w=[1]*6+[-1]*6+[0]*9
    U=matrix([g+(-j)%s for g,s in zip((0,6,12),sizes) for j in range(s)])
    check(mv(U,w)==w and mv(M,w)==[-4*x for x in w],"sharpness vector")
    for g,s in zip((0,6,12),sizes):
        c=[int(g<=i<g+s) for i in range(21)]
        check(mv(U,c)==c==mv(matrix(perms[1]),c),"indicators")
    Z=sub(U,dyad(w))
    check(inner(Z,M)-inner(U,M)==4,"sharp additive correction")
    check(sum(rank(sub(U,matrix(v))) for v in perms[:2])==18,"same-sign ranks")
    print("PASS same-sign correction +4 attained for selected-pair constraints, sizes 6,6,9.")
    # Split-sign construction using a defect that changes sign on a two-cycle.
    # Difference ranks on the centered 19-space are obtained by projecting off w.
    w=[1,-1]+[0]*19
    D=dyad(w)
    C=sub(I,D)
    slots=[(0,2),(2,2),(4,2)]+[(j,3) for j in range(6,21,3)]
    q=[g+(j+1)%s for g,s in slots for j in range(s)]
    P=matrix(q)
    U=matrix([g+(-j+int(g==2))%s for g,s in slots for j in range(s)])
    V=sub(U,[[2*x for x in y] for y in D])
    check(mul(transpose(V),V)==I,"other completion")
    check(mv(U,w)==w and mv(P,w)==[-x for x in w],"opposite signs")
    for g,s in slots:
        c=[int(g<=i<g+s) for i in range(21)]
        check(mv(U,c)==c==mv(P,c)==mv(V,c) and not dot(c,w),"split indicators")
    for O in [I,P]:
        check(rank(mul(sub(U,O),C))==6,"split rank")
    check([rank(sub(U,I)),rank(sub(U,P)),rank(sub(V,I)),rank(sub(V,P))]==[6,7,7,6],"canonical ranks")
    check(rank(sub(I,P))==13,"rank-one increase")
    print("PASS split-sign selected-pair ranks 6,6 and rank(I-P)=13. Both completions map all eight indicators.")
    print("REJECT k >= 21-6-6 for opposite signs. Actual k=8.")
    x=[int(i in (0,2)) for i in range(21)]
    y=[int(i in (1,2)) for i in range(21)]
    check(dot(mv(U,x),mv(V,y))-dot(x,y)==-2*Q(dot(w,x)*dot(w,y),dot(w,w))==1,"crossing correction")
    print("PASS crossing example. Distinct completion signs change an indicator intersection by one.")

def projection_counterexample():
    # The following data are an exact certificate, independent of any search.
    # The normals use the ten consecutive differences and the final (1,1,-2).

    a = [5689, -4517, 5689, 5689, -4076, 5689, -4286, -4286, -4013, -1052]
    normals = [[-147, 59, 21, 12, -75, -4, 58, 32, -54, -54, -1], [0, 163, 75, -41, -36, -43, 34, 13, 31, -55, -36], [0, 0, -174, 17, 64, 8, 44, 56, 48, -21, 47], [0, 0, 0, 173, 55, 16, -77, 51, -75, -23, -19], [0, 0, 0, 0, -182, 55, 81, -18, -6, 40, -47], [0, 0, 0, 0, 0, -151, -81, 54, 33, 88, 23], [0, 0, 0, 0, 0, 0, 170, -2, 0, 30, 78], [0, 0, 0, 0, 0, 0, 0, -175, 32, 24, -76], [0, 0, 0, 0, 0, 0, 0, 0, 144, 141, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, -150, -81], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]
    perms = [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 20, 18], [12, 14, 10, 11, 9, 15, 17, 13, 6, 0, 16, 20, 8, 19, 18, 5, 1, 3, 7, 4, 2], [15, 16, 6, 18, 2, 8, 14, 20, 4, 7, 3, 17, 0, 1, 13, 12, 19, 11, 10, 9, 5], [20, 18, 19, 17, 14, 13, 12, 16, 1, 15, 8, 9, 4, 5, 10, 7, 2, 0, 3, 11, 6], [17, 9, 0, 1, 16, 20, 3, 2, 14, 10, 18, 13, 11, 6, 4, 19, 7, 5, 12, 15, 8], [8, 3, 4, 7, 18, 17, 19, 15, 16, 5, 12, 2, 14, 9, 6, 11, 10, 20, 1, 0, 13], [2, 13, 16, 5, 12, 3, 8, 9, 11, 17, 15, 14, 7, 10, 0, 1, 4, 6, 20, 18, 19]]
    M=support(perms)
    I=matrix(range(21)); U=I
    for z in normals:
        v=[x*t for x in z[:9] for t in (1,-1)]+[z[9]+z[10],z[10]-z[9],-2*z[10]]
        check(sum(v)==0 and dot(v,v)>0,"normal")
        w=mv(U,v)
        U=[[u-2*Q(h*g,dot(v,v)) for u,g in zip(row,v)] for row,h in zip(U,w)]
    check(mul(U,transpose(U))==I,"orthogonality")
    w=[x for x in a[:-1] for _ in (1,2)]+[a[-1]]*3
    check(not sum(w) and mv(U,w)==w,"defect")
    P=matrix(perms[1])
    for j in range(10):
        c=[int((2*j<=i<2*j+2) or (j==9 and i==20)) for i in range(21)]
        check(mv(U,c)==c==mv(P,c),"indicator")
    W=dyad(w);Z=sub(U,W)
    check(mul(transpose(Z),Z)==sub(I,W),"rank-twenty partial isometry")
    X=sub(Z,dyad([1]*21))
    check(mul(transpose(X),X)==sub(sub(I,W),dyad([1]*21)),"centered rank nineteen")
    t=inner(Z,M)
    check(t>Q(951,20)>21 and (Q(951,20)-21)**2>704,"certificate")
    check(inner(U,M)<47,"ordinary completion satisfies the bound")
    h=[rank(sub(U,matrix(v))) for v in perms[:2]]
    check(sum(h)>rank(sub(I,P))==11,"outside pair-transversality hypothesis")
    print("PASS one-partition test: trace(Z^T M) =",t)
    print("REJECT naive rank-one transfer. 21+sqrt(704) < 951/20 < trace(Z^T M).")
    print("Selected completion ranks",*h,"sum exceeds 11. The construction fails the collision hypotheses.")
if __name__=="__main__":
    cycle_table()
    sharp_signs()
    projection_counterexample()

