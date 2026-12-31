"""F25 local four-space controls. All matrices are rational, no RNG or I/O."""
from functools import lru_cache
from itertools import combinations, product
import sys
import sympy as sp
from sympy import Matrix as Mat, eye, zeros, kronecker_product as tensor
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Assertions are part of the test. Run without -O.")

J = Mat([[0, 1], [-1, 0]])
Q = Mat.vstack(zeros(2).row_join(J), (-J).row_join(zeros(2)))
U, V = eye(4)[:, :2], eye(4)[:, 2:]
PI, RHO = [8, 9, 12, 13], [2, 3, 6, 7]
ZERO = zeros(4, 1)


def rank(A):
    return DomainMatrix.from_Matrix(A).rank()


def graph(c):
    return Mat.vstack(eye(2), c*eye(2))


def cross(t):
    b = Mat([1, t])
    return sp.diag(b, b)


def point(t, c):
    return Mat([1, t, c, t*c])


def cloud(k):
    return [eye(4).col(0), eye(4).col(3)] + [
        point(i, i*i) for i in range(1, 2*k-1)]


def slots(X):
    return [U, V] + [z if z != ZERO else zeros(4, 0) for z in X[2:]]


def meet(A, B):
    return A.cols + B.cols - rank(A.row_join(B))


def plane_id(A):
    # Canonical column space even if a slot uses another basis.
    return tuple(A.T.rref()[0])


@lru_cache(None)
def spread(data):
    k = len(data)//2
    # The rank bound for smaller lists follows by extending to k indices.
    for labels in combinations(range(2*k), k):
        assert rank(Mat([data[i] for i in labels])) == 4


def side(X, L):
    assert len(X) == len(L) and len(X) in (8, 10)
    spread(tuple(tuple(a) for a in X))
    for a, A in zip(X, L):
        assert (a == ZERO) == (A.cols == 0)
        assert rank(A) == A.cols <= 2 and rank(A.row_join(a)) == A.cols
        assert A.T*Q*A == zeros(A.cols)
    assert L[0] == U and L[1] == V
    planes = [A for A in L if A.cols == 2]
    crossing = [A for A in planes if meet(A, U) == meet(A, V) == 1]
    count = len({plane_id(A) for A in crossing})
    third = [A for A in planes if meet(A, U) == meet(A, V) == 0]
    return count, min(3, count), int(bool(third))


def null_test(z):
    return tensor(z.T, (Q*z).T)  # zᵀ Q h z in column-major coordinates


def symmetry_dim(L):
    # With z=(1,t,c,ct), degree is at most two in t and two in c.
    # The 3 by 3 rational grid therefore tests the entire polynomial.
    grid = [null_test(point(t, c)) for t, c in product((-1, 0, 1), repeat=2)]
    assert rank(Mat.vstack(*grid)) == 9
    rows = grid + [null_test(a) for a in (ZERO, U.col(1), V.col(0), V.col(1))]
    for A in L:
        if A.cols == 2:
            # The left annihilator of A must kill hA.
            ann = Mat.hstack(*A.T.nullspace()).T
            rows.append(tensor(A.T, ann))
    return 16 - rank(Mat.vstack(*rows))


def paired_dims(L, M):
    # Evaluate the full slice products, including both plane generators.
    R = Mat.hstack(*(tensor(A, B) for A, B in zip(L, M) if A.cols and B.cols))
    p, r = R[PI, :], R[RHO, :]
    # rank(rho on ker pi) by the rank of the stacked projection.
    return 16-rank(R), rank(p), rank(Mat.vstack(p, r))-rank(p)


def avoid(X, Y):
    # The second-component/first-component projection needs no column
    # transport for its baseline rank. Make three successive choices.
    a = [z[2:, :] for z in X]
    b = [z[:2, :] for z in Y]
    I = range(len(X))
    i = next(i for i in I if rank(a[i]) and rank(b[i]))
    def pick(j, l):
        return next(t for t in I if rank(a[j].row_join(a[t])) == 2
                    and rank(b[l].row_join(b[t])) == 2)
    j = pick(i, i)
    l = pick(i, j)
    assert rank(Mat.hstack(*(tensor(a[t], b[t]) for t in (i, j, l)))) == 3


def matched(tag, X, L, wanted):
    m, q, eps = side(X, L)
    assert (m, eps) == wanted
    dim_h = symmetry_dim(L)
    dim_d, pi, rho = paired_dims(L, L)
    assert dim_h == dim_d == 5-q-eps
    assert (pi, rho) == (3+eps, q)
    avoid(X, X)
    low = 2*len(X)+1 <= dim_d + sum(A.cols for A in L)
    print(tag, len(X)//2, m, q, eps, dim_h, dim_d, pi, rho, low, dim_d % 2 == 0)
    return dim_h, dim_d, low


def chart_checks():
    assert Q == Q.T and rank(Q) == 4 and J.T == -J and rank(J) == 2
    for z in (ZERO, V.col(1), U.col(0), point(3,-5), -7*point(3,-5),
              Mat([1, 0, 0, 1])):
        u, v = z[:2,:], z[2:,:]
        assert ((z.T*Q*z)[0] == 0) == (rank(u.row_join(v)) <= 1)
    assert rank(V.col(1)) == 1 and V.col(1)[:2,:] == zeros(2, 1)
    bad_graph = Mat.vstack(eye(2), sp.diag(1, 2))
    assert bad_graph.T*Q*bad_graph != zeros(2)
    print("Zero, vertical, horizontal, repeated, off-cone, nonscalar graph: PASS")


def sharp_checks():
    print("case k distinct_cross q eps dimH dimD pi rho_on_ker_pi low even")
    X = cloud(4)
    for m, eps in product(range(6), range(2)):
        L = slots(X)
        for i in range(m):
            L[i+2] = cross(i+1)
        if eps:
            L[-1] = graph(36)
        h, d, low = matched("diagonal", X, L, (m, eps))
        if m == 5 and eps == 0:
            assert low and d == 2 and h == 2
            assert h > sum(A.cols == 1 for A in L)
    # Repeated slots are genuine plane duplicates with different bases.
    L = slots(X)
    L[2:5] = [graph(1), graph(4), graph(9)]
    matched("several_graphs", X, L, (0, 1))
    for crossing in (True, False):
        X = cloud(4)
        X[3] = point(1,-20) if crossing else point(-20,1)
        A = cross(1) if crossing else graph(1)
        L = slots(X)
        L[2:4] = [A, A*Mat([[1, 3], [2, 5]])]
        assert L[2] != L[3] and plane_id(L[2]) == plane_id(L[3])
        matched("repeated_cross" if crossing else "repeated_graph", X, L,
                (int(crossing), int(not crossing)))
    X = cloud(5)
    X[3] = -3*X[2]
    L = slots(X)
    L[2:4] = [cross(1), cross(1)]
    matched("repeated_column", X, L, (1, 0))
    X = cloud(5)
    X[2] = ZERO
    matched("empty_slot", X, slots(X), (0, 0))


def transport_checks():
    # A third transverse plane maps to the vertical plane on the other
    # side. All individual slot dimensions still agree.
    X = cloud(4)
    L = slots(X)
    L[2] = graph(1)
    Y, M = X.copy(), L.copy()
    Y[2], M[2] = V.col(0), V
    assert side(X, L) == (0,0,1) and side(Y, M) == (0,0,0)
    assert all(A.cols == B.cols for A, B in zip(L,M))
    assert meet(L[2], V) == 0 and meet(M[2], V) == 2
    avoid(X, Y)
    before, after = paired_dims(L,L), paired_dims(L,M)
    assert before[1] == 4 and after[1] == 3
    print("Transverse plane lost: pi", before[1], "->", after[1])
    # Three distinct crossings on the first side collapse on the second.
    X = cloud(5)
    Y = X.copy()
    Y[2:5] = [point(-1,t*t) for t in (1,2,3)]
    L, M = slots(X), slots(Y)
    L[2:5] = [cross(1), cross(2), cross(3)]
    M[2:5] = [cross(-1)]*3
    assert side(X,L) == (3,3,0) and side(Y,M) == (1,1,0)
    assert all(A.cols == B.cols for A, B in zip(L,M))
    assert all(meet(A,P) == meet(B,P) for A,B in zip(L,M) for P in (U,V))
    assert meet(L[2],L[3]) == 0 and meet(M[2],M[3]) == 2
    avoid(X, Y)
    before, after = paired_dims(L,L), paired_dims(L,M)
    assert before[2] == 3 and after[2] == 2
    print("Crossings identified: rho on ker pi", before[2], "->", after[2])


if __name__ == "__main__":
    print("Python", sys.version.split()[0], "SymPy", sp.__version__)
    chart_checks()
    sharp_checks()
    transport_checks()
    print("PASS. Local rational tests only. No generic twin is asserted.")
