# Three independent factors at mass 39

**Lemma F.** Suppose \(R\ge10\), with \(S\le22\) when \(R=10\). Assume all signed coefficient moments through order five vanish. Three matching spaces in direct sum cannot have sum of codimension \(d\ge4\).

Choose a fixed complement and use the three summands as coordinate blocks on every layer (occupied coset of their sum \(U\)). The \(q\) layer points affinely span the quotient. Each layer is a nonzero signed integer array, with zero sums on every fibre in each block. Its mass means its positive weight, equal to half its absolute weight. Disjoint supports ensure that the masses add to 39. Every fixed value in a block gives a nonzero slice on the other blocks, with the same zero-sum property there.

## Selection and small arrays

On \(k\) blocks slicing gives mass at least \(2^{k-1}\). Two values in each block force a multiple of the alternating cube, detected by a product of one linear form per block. Two-block arrays of mass two are thus unit rectangles. Below six, a three-block array has to be the unit alternating cube of mass four. A three-block array killing cubics costs at least six, or at least eight if it also kills quartics. Indeed below eight there are at most three values in each block. Three distinct values admit quadratic selectors, so if quartics vanish, each of three two-block slices kills through degree two, costing at least three by the first two power sums on a generic scalar projection. This would cost nine. Likewise a layer of mass at most seven killing cubics has collinear values in every block, since a noncollinear triple permits affine selectors. These selection arguments use products of a polynomial selecting a value and a polynomial on the remaining blocks. Every degree below the number of blocks vanishes automatically.

One further fact will be useful. A two-block array of mass three killing quadratics has three distinct values in each block. Two values would give opposite slices and even mass. Label its positive sites \((b_i,c_i)\) and its negative sites \((b_i,c_{i+1})\), cyclically, using that a fixed-point-free permutation of three letters is a cycle. The identity
\[
 \sum_{i=1}^3 b_i\otimes(c_i-c_{i+1})=0
\]
forces the \(b_i\) to be collinear by subtracting \(b_3\) and using distinctness of the \(c_i\). Likewise the \(c_i\) are collinear. Both mixed cubic components are nonzero, since quadratic selection of any one value in either block detects the difference in the other.

## Six layers are forced

We have \(d+1\le q\le9\). If \(q=d+1\), affine selectors on the quotient make each layer kill through order four, costing at least \(8q\ge40\). If some layer cubics are nonzero, take one linear functional nonzero on all these tensors. The resulting \(p\) nonzero weights annihilate all quadratic evaluations on their quotient points. If their affine span has dimension \(t\), equality of the positive and negative weighted sums of outer products of augmented coordinates forces at least \(t+1\) weights of each sign. Thus
\[
 1\le t,\quad 2t+2\le p\le q,\quad d\le t+q-p,\quad 6q-2p\le39.
\]
For \(q\le6\) this is impossible. At \(q=7,8,9\) respectively the possible \((p,t)\) are \((4,1)\), \((5,1),(6,2)\), and \((8,3)\). In each, \(d=4=t+q-p\). All the other points are essential for affine spanning and admit affine selectors. Their cost gives \(4p+8(q-p)\ge40\).

Hence every layer kills cubics and costs at least six. Necessarily \(q=6,d=4\). The possible masses are
\[
 (6,6,6,7,7,7),\quad(6,6,6,6,7,8),\quad(6,6,6,6,6,9).
\]
The layer quartics annihilate affine evaluations, whose relation space is one-dimensional. They are proportional, allowing zero. Call a nonzero quartic of a mass-six layer \(H\). In each layer of mass below eight the quartic is nonzero and every block has collinear values. Translate one value per block to zero, which preserves the quartic by lower vanishing. In dual variables each term uses every block by the fibre sums. In each nonzero multihomogeneous component the contribution from each block is a pure power of its line direction. Hence all small layers have the same direction in each block, determined by any such component of \(H\). If every layer is small, all three matching ranks equal one, contradicting \(\dim U=R-4\ge6\).

## A noncollinear block in the exceptional layer

Write \(A,B',C'\) for the three blocks, with noncollinearity in \(A\). This layer has mass eight or nine, so there are three or four values in \(A\).

With **three** values, affine selection forces three slices of mass at least three killing quadratics. All masses are three, and both mixed cubics of each slice are nonzero by the preceding two-block calculation. For either mixed type denote these tensors by \(D_i\) at the values \(x_i\). Their sum is zero by the fibre balances in \(A\). The quartic component linear in \(A\) is, up to a nonzero normalization,
\[
 (x_1-x_3)\otimes D_1+(x_2-x_3)\otimes D_2 .
\]
The two differences are independent, so this is nonzero. It is proportional to the corresponding component of \(H\). Contracting the first factor retrieves \(D_1,D_2\), and \(D_3=-D_1-D_2\). Consequently the directions in \(B',C'\) agree with those of the small layers for every slice. The common small-layer direction in \(A\) lies in the span of these two differences.

With **four** values, at least three slices are rectangles of mass two. Write \(D_i\) for the mixed quadratic of each slice. These tensors annihilate affine evaluations on the four values by cubic vanishing. Three are nonzero, so the four values have affine dimension exactly two and all \(D_i\) are proportional. Quadratic evaluations have selectors on four noncollinear points. For each target a line through two other points avoids it, and a second affine form removes the last point. Thus \(\sum_i x_i^{\otimes2}\otimes D_i\ne0\) by the lower cancellations. This component of the exceptional quartic is proportional to that of \(H\). Its first tensor factor lies in the symmetric square of the difference span after translation, which must therefore contain the small-layer direction in \(A\). All rectangle directions in \(B',C'\) are the common ones of the small layers.

If the last slice has mass three, it is the negative sum of the three rectangles as signed arrays by the fibre sums in \(A\). Partition \(B'\times C'\) by pairs of cosets of the respective common lines. Each rectangle lies in one such cell, so every nonzero cell of that sum is a balanced two-block array of mass at least two. Only one such cell can occur at mass three. Its possible matching differences in either block have the same directions as the rectangles.

In the three-value case each individual slice already has both its directions fixed by the contractions, even if its base point differs from another slice. In both cases all actual \(B',C'\) differences stay in their slices and give ranks one. The \(A\) differences span at most two dimensions over the reals, hence also over the real algebraic field in coefficient coordinates. This would give \(\dim U\le4\).

## Collinearity in the exceptional layer

A nonzero exceptional quartic aligns the directions in every block as before. If that quartic vanishes, each block still has at most two directions over all layers. Thus \(\dim U=6, R=10\) and all three blocks are planes. An outside matching line would be disjoint from at least one of the three pair sums, since the intersection of the three pair sums is zero. That pair together with the line gives three independent blocks of total dimension five, contradicting the already proved necessity \(d=4\) for any such triple of codimension at least four. This reapplies only the necessity of six layers and codimension four at the same configuration, already proved before considering any exceptional layer. Hence every outside rank is at least two. The six outside ranks total at most 16, so at least two are equal to two.

Fix any such outside block \(X\). If transverse to \(U\), its projection gives at least \(d+1-2=3\) classes on the six layers, each with at least two members. Indeed no singleton can vanish alone modulo \(X\). A pair consists of negative translates, because the two layers have a unique relative displacement in \(X\). This forces even total mass. Otherwise the image of \(X\) modulo \(U\) has dimension at most one, giving at least four classes and at least two singletons. Some singleton has mass below eight. Its array vanishes modulo \(X\), so its nonzero quartic dies in the symmetric algebra modulo \(X\cap U\). The common \(H\) is the product of the three fixed direction factors and one linear factor by the fibre sums and collinearity. None of the three fixed directions belongs to \(X\) by disjointness of matching spaces. The quotient symmetric algebra is a domain, so the remaining, fixed factor belongs to \(X\). Applying this to the two outside blocks contradicts their disjointness. This concludes the lemma.

## A second proof for a noncollinear exceptional layer

The local assumptions come from the same six layers in Lemma F. The exceptional array is balanced over the integers, kills degrees through three, has mass at most nine and has a noncollinear first block. Its quartic is proportional, possibly by scalar zero, to a nonzero small-layer quartic with a fixed direction in each block. The latter assertion comes from the *global* fifth moment and the one affine relation on six layer points. It is essential. We prove the contradiction directly, without a final rank count.

**A1. Three values in the first block.** Each of the three values admits an affine selector. Each resulting slice has zero fibre sums and kills degrees through two. It therefore has mass at least three, forcing three unit cycles of mass three as above. Each is supported on six of the nine cells of its three by three array. Their signed sum is zero at every pair of other-block values. As each entry is zero or a unit with sign, every occupied cell occurs in exactly two supports. The three pairwise intersection sizes add in pairs to six, so each equals three.

Choose one scalar linear form in each of the last two blocks separating all its finitely many values across the three slices. The same two forms are used throughout, so the cell overlaps, signs and moment conditions are preserved. Denote the scalar coordinates by \(b,c\).

In a slice label the positive pairs \((b_i,c_i)\) and the negative ones \((b_i,c_{i+1})\) cyclically modulo three. The quadratic constraint
\[
 \sum_i b_i(c_i-c_{i+1})=0
\]
has the general solution \(c_i=u+v b_{i+1}\). The two indicated vectors of values solve a single nontrivial equation and are independent. Distinctness gives \(v\ne0\). The missing pairs are \((b_i,c_{i-1})\), the graph of \(b\mapsto u+v b\). Under the coordinate change \(c\mapsto(c-u)/v\) the signed matrix becomes skew on the three \(b\)-values. Since lower moments vanish, the two nonzero mixed cubics in the original coordinates satisfy
\[
 D_{12}=-vD_{21},\qquad D_{pq}=\sum_{b,c}w_{bc} b^p c^q .
\]

Explicitly \(|D_{21}|=|v(b_1-b_2)(b_2-b_3)(b_3-b_1)|\) by expansion. The coordinate change within a slice was only for this identity. The next comparison uses the same original \(b,c\) in both slices.

Take affine coordinates on the noncollinear first block values making them \((1,0),(0,1),(0,0)\). Translate the first block accordingly. Since all lower moments vanish, translation preserves the fourth tensor. In the quartic the two columns of types \((1,2,1)\) and \((1,1,2)\), without multinomial factors, are now the two mixed cubics evaluated on slices one and two, one slice per row. Proportionality to a small-layer quartic makes the columns proportional because each lies along the same first-block line. For slices \(i,j\), writing the two mixed cubics as a row gives determinant
\[
 D_{21}^{(i)} D_{21}^{(j)}(v_i-v_j).
\]
Both first factors are nonzero, so slices one and two have the same missing slope.

**A2. The three common cells.** Suppose those two slices have \(m\) common rows and \(n\) common columns. Both numbers are at least two, since a single row or column of a unit cycle contains just two occupied cells. If the affine maps agree, they identify the common rows bijectively with the common columns and the common occupied count is \(m(m-1)\), never three. Otherwise the two missing graphs are disjoint because their slopes agree. Each has at least \(m+n-3\) missing cells in the common rectangle, as only \(3-n\) of its \(m\) images can lie outside. The shared occupied count is at most
\[
 mn-2(m+n-3)=(m-2)(n-2)+2 .
\]
This is at most two unless \(m=n=3\). In that case both affine maps take the same triple onto the same triple. Summing their values fixes the intercept once the slope is fixed. This returns to identical maps. The required overlap three is impossible in every case.

**A3. Four values in the first block.** The mixed quadratics are proportional to a nonzero tensor with coefficients giving the unique affine dependence. If none vanishes, any three first-block points are affinely independent. In coordinates \((1,0),(0,1),(0,0),(x,y)\) the dependence is proportional to \((-x,-y,x+y-1,1)\). The first-block factor in type \((2,1,1)\) has matrix
\[
 \begin{pmatrix}x^2-x&xy\\xy&y^2-y\end{pmatrix}
\]
up to scale, of determinant \(xy(1-x-y)\ne0\). This contradicts a pure square. If one quadratic vanishes, that slice has mass three and the other three points lie on a line. Quadratic selection on that line shows the same first-block factor is a nonzero square along its direction. Thus the small-layer first-block direction is parallel to that line. An affine form vanishing on it and equal to one at the remaining point selects the mass-three slice. Multiplying by a mixed cubic detecting this slice gives nonzero evaluation. The constant part contributes zero by lower vanishing and the linear part kills the small-layer direction, contradicting proportionality.

## Local controls

Use first-block labels \((1,0),(0,1),(0,0)\), second-block labels \((0,1,2,4)\) and third-block labels \((2,0,4,3)\). Take three slices \(P,Q,-P-Q\) with
\[
 P=\begin{pmatrix}1&-1&0&0\\0&1&-1&0\\-1&0&1&0\\0&0&0&0\end{pmatrix},
 \qquad
 Q=\begin{pmatrix}0&1&0&-1\\0&-1&1&0\\0&0&0&0\\0&0&-1&1\end{pmatrix}.
\]
Every fibre sum and every moment through degree three vanishes at mass nine. The two quartic columns of the three-value test form
\[
 \begin{pmatrix}4&8\\-12&-12\end{pmatrix}
\]
with determinant 48. This refutes an exclusion from local cubic vanishing alone. The example fails the common quartic condition, and does not supply nine matchings of a planar collision. For comparison, \(P,-P\) at \((1,2),(0,0)\) give a balanced mass-six layer with the same lower vanishing and quartic rows \((4,8),(8,16)\). Changing only the last third-block label from 3 to 5 in the mass-nine example preserves the balances but breaks cubic vanishing.


For the three slices in the mass-nine example the missing maps are \(4-2b,\ 4-b,\ 4-b/2\), respectively. Their common intercept alone is insufficient. The mixed cubic rows are \((4,8),(-12,-12),(8,4)\), so every pair has determinant of absolute value 48. Translating the third coordinate of \(P\) by two gives a different parallel missing graph and exactly two shared occupied cells with \(P\). This attains the bound in A2 but cannot supply a cancelling third unit cycle.
