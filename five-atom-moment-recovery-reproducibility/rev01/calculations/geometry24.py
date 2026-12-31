"""Exact, local F24 controls. Run with Python 3 + SymPy, no optimizer (-O)."""
from itertools import combinations
from math import comb
from sys import version_info
import sympy as sp
from sympy import Matrix as M, eye, zeros, kronecker_product as kron
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Assertions are required. Run Python without -O.")

G = M([[0, 0, 1], [0, -2, 0], [1, 0, 0]])
def sq(u):
    return M([1, u, u*u])

def rank(A):
    return DomainMatrix.from_Matrix(A).rank()

def rows(blocks, n):
    return M.vstack(*blocks) if blocks else zeros(0, n)

def cols(vectors, n):
    return M.hstack(*vectors) if vectors else zeros(n, 0)

def full_spark(H):
    return all(H[list(J), :].det() != 0
               for J in combinations(range(H.rows), H.cols))

def probes(k, params, duplicate=False):
    # A None parameter produces a zero *projected* probe, with a nonzero tail.
    n = 2*k
    assert len(params) == n
    H = zeros(n, k)
    for i, u in enumerate(params):
        if u is not None:
            H[i, :3] = sq(u).T
        for a in range(3, k):
            H[i, a] = (13*(i+1)**(a+1) + 29*(a+1)*(i+3)**2 + 11) % 101 - 50
    if duplicate:
        H[n-1, :] = H[0, :]
    return H

def variation(H, gram=G):
    n = H.rows
    X = H[:, :3]
    images = [X[i, :].T for i in range(n)]
    active = [i for i, x in enumerate(images) if x != zeros(3, 1)]
    N, extra = [], []
    for i, x in enumerate(images):
        assert (x.T*gram*x)[0] == 0
        N.append(kron(eye(n).row(i), x.T*gram))
        for j in active:
            y = images[j]
            a = x[0]/y[0]  # nonzero leading coefficient on each active image
            if x == a*y:
                # d_i - a d_j must be a multiple of y.
                perp = M.hstack(*y.T.nullspace()).T
                extra.append(kron(eye(n).row(i) - a*eye(n).row(j), perp))
    D = kron(H, eye(3))
    normal, sync = rows(N, 3*n), rows(N+extra, 3*n)
    return (len({tuple(images[i]/images[i][0]) for i in active}),
            rank(normal*D), rank(normal), rank(sync*D), rank(sync))

def covered(H, gram=G):
    # CountClaim with one representative per active projective class.
    # An inactive label gets c_i=0 and points to the first mark.
    n, k = H.shape
    X = H[:, :3]
    mark = list(dict.fromkeys(tuple(X.row(i)/X[i,0]) for i in range(n) if X[i,0]))
    m = len(mark)
    assert m
    normal = rows([kron(eye(m).row(j), M(z).T*gram) for j,z in enumerate(mark)],3*m)
    V = cols(normal.nullspace(),3*m)
    C, U = zeros(n,m), zeros(3*n,n)
    for i in range(n):
        c = X[i,0]
        j = mark.index(tuple(X.row(i)/c)) if c else 0
        assert X.row(i).T == c*M(mark[j])
        C[i,j] = c
        U[3*i:3*i+3,i] = M(mark[j])
    L = M.hstack(-kron(H,eye(3)),kron(C,eye(3))*V,U)
    r = rank(L)
    assert L.cols-r >= 4+m
    if r == 3*n and gram == G:
        assert m >= k+4
    return m,r,3*n

def chart_test():
    a = 11
    E = M([[a*a,-2*a,1],[-a,1,0],[1,0,0]])
    assert E.det() != 0 and E.T*G*E == G
    inf = M([0,0,1])
    cloud = [sq(2),-3*sq(2),sq(0),2*inf,zeros(3,1)]
    assert rank(cols(cloud, 3)) == 3
    for x in cloud:
        z = E*x
        t = z[1]/z[0] if z[0] else 0
        assert z == z[0]*sq(t)
    # NullPairClaim needs the first entry nonzero.
    assert zeros(1,3)*G*inf == zeros(1,1) and rank(inf) == 1
    print("Affine chart + infinity, repeat, zero: PASS. First-zero null-pair mutation rejected.")

def motion_tests():
    print("k case   full-spark distinct normal(achieved/needed) synchronized(achieved/needed)")
    expected = {
        4: [(True,8,8,8,8,8), (True,7,8,8,8,9), (False,6,8,8,8,10),
            (True,7,7,7,8,10), (False,7,7,8,7,9)],
        5: [(True,10,10,10,10,10), (True,9,10,10,11,11), (True,8,10,10,11,12),
            (True,9,9,9,11,12), (False,9,9,10,9,11)]}
    for k in (4,5):
        n = 2*k
        p = list(range(n))
        for number, (label, us, dup) in enumerate((
              ("distinct",p,False), ("repeat",p[:-1]+[0],False),
              ("two repeats",p[:-2]+[0,1],False),
              ("zero",p[:-1]+[None],False), ("duplicate H",p[:-1]+[0],True))):
            H = probes(k, us, dup)
            fs = full_spark(H)
            m, a, b, c, d = variation(H)
            assert (fs,m,a,b,c,d) == expected[k][number]
            mc, got, need = covered(H)
            assert mc == m and need == 3*n
            assert got == {4:[24,23,22,23,22],5:[30,30,29,30,28]}[k][number]
            print(k, label, fs, m, f"{a}/{b}", f"{c}/{d}", f"cover {got}/{need}")
        H = probes(k,[None]*n)
        assert variation(H) == (0,0,0,0,0)
        print(k,"no active images, normal and synchronized tests vacuous")
        H = probes(k,p[:k+3]+list(range(k-3)))
        weak = variation(H,zeros(3))
        assert weak == (k+3,0,0,2*(k-3),2*(k-3))
        assert covered(H,zeros(3)) == (k+3,3*n,3*n)
        print(k,"zero Gram, weakened count fails",weak)
        # A single nonzero representative, all c_i=0, P=0, Z=v=u=0.
        # This covers *every* probe variation if surjectivity is dropped.
        P = zeros(3,k)
        assert not P.rank() and P*H.T == zeros(3,n) and G[0,0] == 0 and 1 < k+4
        print(k,"zero P, weakened count fails with one mark")

def graph_data(us, vs, weights):
    n = len(us)
    assert n == len(vs) == len(weights) and all(weights)
    X = cols([sq(u) for u in us],3).T
    Y = cols([w*sq(v) for w,v in zip(weights,vs)],3).T
    assert rank(X) == rank(Y) == 3
    assert all((u==a)==(v==b) for u,v in zip(us,vs) for a,b in zip(us,vs))
    assert (X*G*X.T).diagonal() == (Y*G*Y.T).diagonal() == zeros(1,n)
    A = rows([kron(X.row(i),Y.row(i)) for i in range(n)],9)
    C = rows([kron(X.row(i).T.hat(),Y.row(i)) for i in range(n)],9)
    # Verify regrouping via squares of (1,u,v,uv) before projectivizing.
    E = [M([[1,u,v,u*v]]) for u,v in zip(us,vs)]
    assert rank(rows([kron(z,z) for z in E],16)) == rank(A)
    return X,Y,A,9-rank(C)

def extend_gale(X,Y):
    # Choose extra rational columns in ker(Y^T), then extend Y to ker(H^T).
    n = X.rows
    k = n//2
    assert X.T*Y == zeros(3)
    N = cols(Y.T.nullspace(), n)
    D = M(N.cols,k-3,lambda i,j: (11*(i+4)**(j+3)+7*i*(j+1)) % 89 - 41)
    H = X.row_join(N*D)
    J = Y
    for z in H.T.nullspace():
        if rank(J.row_join(z)) > J.cols:
            J = J.row_join(z)
    assert H.cols == J.cols == rank(H) == rank(J) == k
    assert H.T*J == zeros(k)
    return H,J

def graph_tests():
    w = [(-1)**i*comb(7,i) for i in range(8)]
    u = list(range(1,9))
    for case, us, vs, ws, expected in (
            ("graph",u,u,w,(5,1,True)),
            ("no Gale",u,u[:-1]+[9],w,(6,0,False)),
            ("distinct",[2,13,4,10,6,21,7,19],[2,13,5,11,6,21,8,20],
             [sp.Rational(405,209),sp.Rational(405,154),-6,-10,
              -sp.Rational(27,7),-sp.Rational(27,38),15,1],(7,0,True)),
            ("exception twice",u+[9,9],u+[10,10],w+[1,-1],(6,0,True))):
        X,Y,A,dim = graph_data(us,vs,ws)
        orth = X.T*Y == zeros(3)
        assert (rank(A),dim,orth) == expected
        assert len(set(us)) == len(set(vs)) == (9 if case=="exception twice" else 8)
        if orth:
            H,J = extend_gale(X,Y)
            assert full_spark(H) and full_spark(J)
            h,j = variation(H),variation(J)
            for Z in (H,J):
                e = Z[0:3,0:3]
                assert rank(e)==3 and all(Z[3,:3]*e.inv())
            if case == "graph":
                assert h[3] < h[4] and j[3] < j[4]
            else:
                assert h[3] == h[4] and j[3] == j[4]
            print(case, "Gale k",H.cols,"R",rank(A),"maps",dim,
                  "both full spark, synchronized ranks",h[3:],j[3:])
        else:
            assert all(z[-1] == 0 for z in A.T.nullspace())
            print(case,"R",rank(A),"maps",dim,"last coefficient forced zero")

B = sp.diag(G,-G,M([[0,1],[1,0]]))
S = eye(8)[:,[0,1,2,6]]
T = eye(8)[:,[3,4,5,6]]
U = eye(8)[:,[3,4,5,7]]

def radical(k, modes, incidence=False, tilt=False):
    n = 2*k
    assert len(modes)==n
    assert not tilt or modes==["line"]*n
    assert rank(B)==8 and rank(S.T*B*S)==rank(T.T*B*T)==3
    assert S.T*B*S == sp.diag(G,0) and T.T*B*T == sp.diag(-G,0)
    assert S.T*B*T == zeros(4) and rank(S.row_join(U))==8
    all_left, all_right = [], []
    left, right, blocks, pairs, cuts, lsizes = [], [], [], [], [], []
    H = probes(k,list(range(1,n+1)))
    A = S.row_join(zeros(8,k-4))
    for i,kind in enumerate(modes):
        u = i+1
        v = (u**3+7*u+2) % 89
        x,y = sq(u),sq(v)
        X,Y = S[:,:3]*x,T[:,:3]*y
        r,s = eye(8).col(6),eye(8).col(7)
        c = H[i,3] if tilt else 0
        if kind in ("line","plane","unmarked"):
            tangent = S[:,:3]*M([0,1,2*u]) + T[:,:3]*M([0,1,2*v])
            W = cols([X+c*r,Y,tangent,s-c*S.col(2) if kind=="line" else r],8)
            if kind=="unmarked":
                # Both selected vectors may vanish despite two nonzero slices.
                x,y = zeros(3,1),zeros(3,1)
        else:
            assert kind in ("empty","axis")
            W = (S[:,:3]+T[:,:3]).row_join(s if kind=="empty" else r)
            x,y = zeros(3,1),zeros(3,1)
        assert rank(W)==4 and W.T*B*W==zeros(4)
        C = cols(W.T.nullspace(),8).T
        assert rank(C)==4 and C*W == zeros(4)
        L = cols((C*S).nullspace(),4)
        N = cols((C*T).nullspace(),4)
        dim = {"line":1,"plane":2,"unmarked":2,"empty":0,"axis":1}[kind]
        assert L.cols == N.cols == dim
        lsizes.append(dim)
        all_left.append(L)
        all_right.append(N)
        assert C*(S[:,:3]*x+c*r) == C*T[:,:3]*y == zeros(4,1)
        if kind in ("plane","unmarked","axis"):
            assert C*r == zeros(4,1)
            left.append(L)
            right.append(N)
        else:
            assert C*r != zeros(4,1)
        # Direct quotient tangent equations. All covectors vanishing on
        # S+W must vanish on the image of every column of L.
        Z = cols(S.row_join(W).T.nullspace(),8)
        if Z.cols and L.cols:
            blocks.append(kron(L.T,Z.T*U))
        pairs.append(kron(x.T,y.T))
        if incidence:
            assert C*A*H.row(i).T == zeros(4,1)
            cuts.append(kron(H.row(i),C))
    D = 16-rank(rows(blocks,16))
    R = rank(rows(pairs,9))
    l,m = rank(cols(left,4)),rank(cols(right,4))
    assert D+R <= 16 and D+R+l+m <= 17
    if incidence:
        d = 8*k-rank(rows(cuts,8*k))
        assert full_spark(H) and rank(A)==4
        if tilt:
            assert d==2 and n+1 > k+d
            l0,m0 = rank(cols(all_left,4)),rank(cols(all_right,4))
            assert l0==4 and m0==3 and D+R+l0+m0 > 17
            print(k,"no common line, d",d,"D+R+all spans",D+R+l0+m0,
                  "both invalid strengthenings rejected")
        else:
            assert n+1 == k+d
            print(k,"all-plane incidence, strict bound sharp, d",d)
    return "".join(str(a) for a in lsizes), D, R, l, m

def radical_tests():
    print("k case (slice dimensions, D, R, left span, right span)")
    for k in (4,5):
        n = 2*k
        for p in (0,1,2,3,n):
            result = radical(k,["plane"]*p+["line"]*(n-p),p==n)
            _,D,R,l,m = result
            assert R == min(n,9) and l == m == (min(p+1,4) if p else 0)
            assert D+R+l+m == (17 if p else 16)
            print(k,p,"planes",result)
        for name,pattern,expected in (
                ("empty",["empty"]*n,(16,0,0,0)),
                ("radical axis",["axis"]*n,(15,0,1,1)),
                ("unmarked",["unmarked"]*n,(9-min(n,9),0,4,4)),
                ("mixed",["plane","line","axis","empty"]+["line"]*(n-4),
                 {4:(7,6,2,2),5:(5,8,2,2)}[k])):
            result = radical(k,pattern)
            assert result[1:] == expected
            print(k,name,result)
        radical(k,["line"]*n,True,True)
    # Dropping restriction rank 3 permits a null 3-space and a null
    # plane missing one of the two independent radical directions.
    K = sp.diag(M([[0,1],[1,0]]),0,0)
    L = eye(4)[:,[0,2,3]]
    assert rank(K)==2 and rank(L)==3 and L.T*K*L==zeros(3)
    assert rank(L[:,:2].row_join(cols(K.nullspace(),4)))==3
    print("Restriction rank 2: both naive extensions of the slice conclusion fail.")

if __name__ == "__main__":
    print("Python", ".".join(map(str, version_info[:3])), "SymPy",sp.__version__)
    chart_test()
    motion_tests()
    graph_tests()
    radical_tests()
    print("PASS. Exact finite controls only. No genericity or recovery assertion.")
