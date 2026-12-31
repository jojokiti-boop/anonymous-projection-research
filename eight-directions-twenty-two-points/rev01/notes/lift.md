# Seven triples, extremal chamber counts and independent abscissae

This supplement gives a geometric argument, an optional finite proof and a control for the possibility of seven real triple lines. It uses the notation of the lifted configuration. The chamber bound is needed only when no plane contains four of the lifted directions. The elementary derivative argument works without the bound on the number of collinear points.

## Collinearity constraints

Let \((s_i,c_i)\), \(1\le i\le N\), be a noncollinear real configuration with the \(s_i\) algebraically independent over the rationals. The \(c_i\) can be arbitrary real numbers. Let \(L\) range over all lines containing at least three of these points. Write \(p_L\) for their numbers of points. Then
\[
                     \sum_L (p_L-2)\le N-3.
\]

For a line \(L\), fix two of its labels \(i,j\) and construct one row for each other label \(k\) on it. At a variable vector \(x\), the row \(r(x)\) is zero except for entries \(x_j-x_k,x_k-x_i,x_i-x_j\) in positions \(i,j,k\). Let \(A(x)\) stack the rows. Each row kills both \(\mathbf 1\) and \(x\), and at \(s\) it kills \(c\).

Set \(d=\operatorname{rank} A(s)\). Every minor of order \(d+1\) vanishes identically since it is a rational polynomial vanishing at \(s\). Some minor of order \(d\) remains nonzero near \(s\), with the usual empty minor if \(d=0\). Thus there is a differentiable vector \(c(x)\) near \(s\) having \(c(s)=c\) and \(A(x)c(x)=0\). Indeed, keep the nonpivot entries at their original values and solve the pivot rows for the pivot entries. Those rows span the whole row space near \(s\).

Write \(J\) for the derivative of \(c(x)\) at \(s\). On the three labels of a row in \(L\), write \(c=m_Ls+b_L\mathbf 1\). For every infinitesimal displacement \(dx\), differentiation gives
\[
 r(s)J\,dx=-(dr)c=-m_L(dr)s=m_Lr(s)\,dx .
\]
The last two equalities use \(r(x)\mathbf 1=0\), \(r(x)x=0\) and the fixed support of the row. Thus each row is a left eigenvector of one common matrix. Rows of one line are independent by their separate third labels. Distinct lines of the same slope have disjoint label sets since they are parallel. Finally the eigenspaces for distinct eigenvalues form a direct sum, as one sees by multiplying any proposed relation on the right by the product of \(J-m I\) for all eigenvalues except one. This proves row independence. All rows annihilate the three independent columns \(\mathbf 1,s,c\), which proves the inequality.

The reasoning uses local freedom in the abscissae. Differentiating an equality at just a single configuration without justifying the local family would be invalid.

## The equality case of the chamber argument

Suppose the eight directions \((-s_i,1,c_i)\) span three-space and no four lie in a plane. Coplanarity of three lifted directions means collinearity of the three points above, by taking the determinant. The central arrangement in the dual has \(58-2t_3\) chambers. The usual support-line argument assigns a different exposed site to each chamber. A signed configuration with at most 22 positive and as many negative occurrences therefore requires \(t_3\ge7\).

If \(t_3=7\), every one of the 44 labels is a different exposed vertex and each chamber has precisely one vertex. In detail, the sets of possible unique maximizers on distinct chambers are nonempty and mutually disjoint, and there is no label to spare. The maximizer on an entire open chamber is unique, since any vertex tied at a functional there can be selected by a small perturbation toward a functional exposing that vertex. On the relative interior of a common wall away from other planes, precisely the two adjacent vertices maximize. Both do by continuity, and any additional one could again be selected nearby. In particular the two vertices form an edge. The opposite-sign partner of either vertex on a line parallel to the wall's marked direction also maximizes at the wall. It is therefore the other endpoint. Every line through a vertex parallel to any marked direction contains exactly one other vertex, since three collinear vertices are impossible. Thus the matchings are uniquely determined, including any pairs outside the edges. Signs alternate across each wall and agree up to a global sign with the product of the eight chamber signs, because generic segments crossing one wall at a time give connected adjacency.

The preceding collinearity argument rules out both seven and eight triple lines immediately. Indeed \(t_3\le 8-3=5\), so at least 48 chambers are necessary. Additional compatibility of the nonedge matchings cannot make an excluded direction arrangement possible.

## An alternative exact finite argument

The following check bypasses the derivative of the incidence family altogether. Take any seven triple lines, even if there are more. Their seven triples cannot share a pair of labels because a pair determines its line. Choose one triple and relabel it 012 using labels 0 through 7. For the remaining triples recursively select a lexicographically later triple containing no previously used pair. Every admissible family containing 012 appears exactly once, since 012 is lexicographically first. The 2,760 families break up into 30 supported on seven labels and 2,730 on eight. Counting a family with a marked triple before normalizing the labels gives \(2760\binom83/7=22080\) possibilities without the anchor. There is no assumption of geometric realizability.

For each family let \(u\) be the number of used labels. Evaluate the seven incidence rows at the single integer tuple
\[
                    (1,3,5,8,14,23,36,57).
\]
In every case some minor of order \(u-2\) is nonzero. Each such minor is a polynomial with integer coefficients, so the same conclusion holds at any algebraically independent abscissae. The restricted kernel on the used labels is then exactly the span of the constant and abscissa columns. The height column on all used labels is affine, which contradicts the prohibition on even four collinear points.

The checker code/incidence.py produces and checks data/incidence.csv. Each record lists the seven triples, the used labels, the selected zero-based row indices and column indices in determinant order, and the signed minor. Elimination proposes the minor. An independent subset expansion computes the determinant, counting inversions of column choices. The tuple in this check is a witness for polynomial nonvanishing only.

## Negative control

For \(s=(0,1,2,3,4,5,6,7)\) the height column \((0,0,0,10,12,15,20,30)\) gives precisely the seven triple lines
\[
                 012,036,045,137,146,247,256 .
\]
The checker evaluates all 56 triple determinants. The incidence matrix has rank five here and six at the witness above. This example really does give 44 chambers for the specified directions. It shows why simply ruling out eight real triple lines would leave a gap. It does not supply any signed support, any matching family on that support or any collision.
