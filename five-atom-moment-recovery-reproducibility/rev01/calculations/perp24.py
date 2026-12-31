"""Exact tests of the common four-space, including null and non-null lines."""
from sympy import Matrix, eye, diag, zeros
if not __debug__: raise RuntimeError('enable assertions')
G=Matrix([[0,0,1],[0,-2,0],[1,0,0]])
b=diag(G,-G,Matrix([[0,1],[1,0]]))
S=eye(8)[:,:3]
T=eye(8)[:,3:6]
U=eye(8)[:,6:]
V=S.row_join(U)
def ns(M):
 return Matrix.hstack(*M.nullspace()) if M.nullspace() else zeros(M.cols,0)
def base(A):
 return Matrix.hstack(*A.columnspace()) if A.rank() else zeros(A.rows,0)
def sect(A,B):return base(A*ns(A.row_join(-B))[:A.cols,:])
def perp(A):return ns(A.T*b)
def sub(A,B):return A.row_join(B).rank()==B.rank()
def eq(A,B):return A.rank()==B.rank() and sub(A,B)
def marks(t):
 return S*Matrix([1,t,t*t]),T*Matrix([1,t,t*t]),S*Matrix([0,1,2*t])
def slot(t,mode):
 x,y,h=marks(t)
 # For a non-null line in U correct its norm 2 by h of norm -2.
 return x.row_join(y).row_join([U[:,0],U[:,1],h+U[:,0]+U[:,1]][mode])
def test(pattern):
 common=eye(8)
 for t,mode in enumerate(pattern):
  W=slot(t,mode)
  assert (W.T*b*W).is_zero_matrix
  assert sect(S,W).rank()==sect(T,W).rank()==1
  P=sect(V,S.row_join(W))
  assert P.rank()==4
  u=base(perp(S.row_join(W))[6:,:])
  assert u.rank()==1 and bool((u.T*b[6:,6:]*u).is_zero_matrix)==(mode!=2)
  line=U*ns(u.T*b[6:,6:])
  assert eq(line,sect(P,U))
  assert eq(line,U*sect(V,W)[6:,:])
  common=sect(common,P)
 return common
for k in (4,5):
 for mode in (0,2):
  ans=test([mode]*(2*k))
  assert ans.rank()==4 and sub(S,ans)
  print('k',k,'common line',('null' if mode==0 else 'non-null'),'intersection',ans.rank())
 # Three independent vectors alone do not force their targets equal.
 a=test([0,1,0])
 assert eq(a,S)
 assert Matrix.hstack(*(marks(t)[0][:3,:] for t in range(3))).det()!=0
 print('k',k,'basis only, mixed targets, common dimension',a.rank())
 # An empty slice adds no linear condition on maps, yet can lose the common line.
 assert eq(sect(test([0]*(2*k-1)),S),S)
 print('k',k,'empty last slice destroys the excess intersection')
print('No generic incidence claims. Exact projected-line tests PASS')
