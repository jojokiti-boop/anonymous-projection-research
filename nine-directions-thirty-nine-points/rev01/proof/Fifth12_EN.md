# Four quadratic increments at coefficient dimension twelve

The input here is \(r=2,R=12,S=27\), seven singletons, four edges, no larger faces and zero slack. It occurs on 60 raw rows. The other two rows at this triple, 174 and 202, take the short cubic test. We prove a contradiction for the word with nine threes (I12) and fifth-moment vanishing for the other words (F12).

The proof has two branches after the projective count. I12 stops at the count. For F12 the exact load bounds the dimension cost of a residual matrix. The separate estimate on constant normals supplies its common factor. Neither of these two arguments presupposes the other.

## D1. Fields, filtration and the saturated determinant

Use the same lift, its actual matching spaces \(A_i\) over the real algebraic numbers \(F\), the same two physical forms, the same nine independent nodes \(z_i\) and the same transcendence basis as in Section 2. Use a finitely generated field \(H\subset\mathbb R\) over \(F\) containing the lift and projection data, and set \(L=H(t)\). Partial derivatives fix \(t\). The coefficient spaces extend from \(F\) first to \(H\) and then to \(L\). Constant below means independent of \(t\), so such a vector may have entries in \(H\) that are changed by slope derivatives.

Write \(E_1\) for the span through order one in \(V_L^*\), including \(P=A+tB\). There must be seven independent first slope classes modulo the original and auxiliary columns. Each uses a bit. Seven bits leave no first auxiliary class, nor any higher bit. Thus the dimensions by degree are \(1,7,4\). The auxiliary derivatives are multiples of \(P\), since they were given priority. The two slope relations have coefficients \(t-z_i,(t-z_i)z_i\) and every two-column minor is nonzero. Any seven slope classes are a basis. Put
\[
 E=V_L^*/E_1,\quad N=E_1^\perp,\quad
 Q_{ij}=[\partial_i\partial_j P]\in E,\quad
 U_i=\langle Q_{ij}:1\le j\le9\rangle,\quad h_i=\dim_L U_i .
\]
Differentiating a first-order relation shows the product is defined on classes. Thus any seven labels supply products spanning \(E\). Reselecting representatives preserves the degree dimensions and actual caps. It need not preserve an edge set or its frequency vector.

Let \(M_b\) be the kernel of the evaluation map on polynomial covectors over \(H\),
\[
 {\cal E}_b:(V_H^*)^{b+1}\longrightarrow\bigoplus_i A_{i,H}^*,
 \qquad C\longmapsto (C(z_i)|_{A_i})_i .
\]
Take \(P\), seven basis first derivatives, and any four second derivatives independent modulo \(E_1\). Multiply each column by \(t-z_i\) once per **distinct** slope used. These columns pass all nine tests. The determinant is nonzero. At each node a constant row change puts a basis of \(A_i\) first, so the determinant is divisible by \(\prod_i(t-z_i)^{a_i}\), of degree 27. The column degrees total at most \(1+7\cdot2+4\cdot3=27\). If \(Q_{ii}\ne0\), we could select this square and use only one node factor for it, costing at most 26. Hence \(Q_{ii}=0\) for all \(i\). Selecting \(i\) among the first seven and starting the four products with a basis for \(U_i\) puts a factor \(t-z_i\) in \(1+h_i\) columns. Multiplicity is at least \(\max(a_i,1+h_i)\), so \(1+h_i\le a_i\).

We have equality of determinant degrees. All twelve leading vectors are independent. Replacing one column by any polynomial passing the tests preserves divisibility by the same product. Cramer's rule therefore gives a basis over \(H[t]\) for the entire module of passing columns. The degree of a nonzero combination is the maximum of the column degree plus its multiplier degree over nonzero terms. Consequently
\[
 \dim_H M_1=1,\quad \dim_H M_2=2+7=9.
\]
The transpose of \({\cal E}_b\) sends \((v_i)\) to \((\sum_i z_i^j v_i)_{0\le j\le b}\). The stress space \(\mathcal S=\ker{\cal E}_1^\top\) has dimension \(27-(24-1)=4\). Crucially,
\[
 \dim\ker{\cal E}_2^\top=27-(36-9)=0.
\]
This is the left kernel of the degree-two evaluation map. Its right kernel \(M_2\) is nine-dimensional.

## D2. Duality and the three Vandermonde equations

First take \(v\in\mathcal S\) over \(H\). Write \(\lambda_v(t)=\sum_i v_i/(t-z_i)\). For any passing column \(C=\sum_{j=0}^3 C_jt^j\),
\[
 C(t)(\lambda_v)=\sum_i\frac{(C(t)-C(z_i))(v_i)}{t-z_i}
 =C_3\Big(\sum_i z_i^2 v_i\Big).
\]
Thus \(\lambda_v\) kills the eight lower columns and belongs to \(N=E^*\). The four cubic evaluations determine \(v\). If all vanish, the same is true on each of the lower columns multiplied up to degree three, since \(\lambda_v\) kills it. Independence of the twelve leading vectors gives \(\sum z_i^2 v_i=0\), hence \(v=0\) by the left-kernel computation. In a constant stress basis the four cubic evaluations form an invertible **constant** matrix. It remains invertible over \(L\), proving \(\mathcal S\otimes_H L\simeq E^*\). Independence of residues over \(H\) alone would not justify this extension.

Differentiate the equations on fixed \(F\)-bases, then insert \(v_i\) and sum. First order gives \(B(v_i)=0\) at each label. Second order gives skew symmetry of \(\Phi(v)_{ij}=(\partial_j B)(v_i)\) and vanishing of \((\partial_u B)(v_i)\) for auxiliary \(u\), as in Section 5. The columns of \(\Phi\) kill \(1,z\) by the stress equations. Also
\[
 0=(\partial_j A)\Big(\sum_i z_i v_i\Big)
   =-\sum_i z_i^2\Phi(v)_{ij}-z_j B(v_j).
\]
Thus columns and rows kill \(1,z,z^2\). This gives the third relation without a second change of projection. Equivalently, variations of the two physical forms give slope velocities spanning these three vectors. Their changes of \(B\) annihilate \(v_i\in\ker M\).

For \(i\ne j\) the pairing with the rescaled pair column is constant. Its value at \(z_i\) is obtained by cancelling the pole there and using the differentiated node equation. It gives
\[
 (t-z_i)(t-z_j)\lambda_v(Q_{ij})=-(z_i-z_j)\Phi(v)_{ij}.
\]
Only after this calculation on an \(H\)-basis do we extend linearly to \(L\). No pole of a variable multiplier is evaluated. Apply the Vandermonde test to \(\Phi\), which has the same nonzero positions as the unweighted pairing matrix. Every nonzero row needs at least four partners. Since the diagonal vanishes, any nonzero functional on \(E\) sees at least five row spans. In particular a hyperplane contains at most four whole row spans, counting zero rows too.

## D3. A projective triangle

Suppose all \(h_i\le2\). In any two-dimensional row there are at least four entries outside each specified line, by choosing a functional vanishing on that line but not on the row. Taking the line of a nonzero entry gives at least five nonzero partners. If all nonzero rows were lines, one row and four partners would lie on one line, already impossible. Thus a two-space \(X\) occurs. Among its nonzero partners some row is not contained in \(X\), hence is a distinct two-space \(Y\) meeting it in a line \(p\).

Each of \(X,Y\) has four or more partners outside \(p\) among the remaining seven labels. A common one has row span \(Z\) generated by a vector in \(X\setminus p\) and one in \(Y\setminus p\). These and \(p\) span \(X+Y\). The three projective lines have distinct vertices in this projective plane. Count for each line and each of its two vertices the nonzero contacts away from that vertex. At least \(3\cdot2\cdot4=24\) contributions are needed.

* The six directed internal contacts contribute at most six in total, each at a vertex.
* At most one further row lies in \(X+Y\), a vector hyperplane. It contributes at most six.
* Every other row meets \(X+Y\) in at most a vector line. A point off the vertices contributes at most two on a single side. A vertex contributes at most one on each of two sides.

Without a fourth inside row the bound is 18. With it the bound is \(6+6+5\cdot2=22\). Both are impossible. Hence some \(h_i\ge3\), excluding all nine threes.

**Corollary.** A symmetric bilinear form on \(E\) making every \(U_i\) totally isotropic is zero. A row of dimension four suffices immediately. With a row of dimension three, a nonzero diagonal polynomial vanishing on it has its defining linear form as a factor. The other factor is linear too. By the domain property on each row, the two hyperplanes would cover all nine row spans, but they cover at most eight. Polarization proves the claim. This works without any rank or splitting assumption on the form.

## D4. Fifth tensor

Now some \(a_i\le2\). For the signed fifth tensor \(T\) put \(T_j=T(P(t)^j,-,\ldots,-)\). At node \(i\) each tensor vanishes modulo \(A_i\). Pair \(T_4\) with each rescaled basis column. Nine zeros in degree at most seven give \(T_4=0\). Differentiate the identity on fixed algebraic covectors and only then insert derivatives as arguments. Differentiating at fixed \(t\) puts \(T_3\) on \(N=E_1^\perp\), so it induces a bilinear form on \(E\). Pair with two **unscaled** second derivatives whose pairs share a label. The polynomial has degree at most five and vanishes at six or more nodes outside their union. Each row span is totally isotropic. The corollary gives \(T_3=0\).

Thus \(C=T_2\) is a cubic supported in \(N\) of parameter degree at most two. Indeed \(T_3=0\) and its first derivatives give this support statement because the tensor of the coefficient sites has entries over \(F\). We show \(C=0\) below. Given this, \(T_1\) descends to \(E\). Write \(D_i=\partial_iP\). The derivative of \(T_2=0\) gives the following zero before its arguments are varied. Differentiating \(T(P,D_i,-,-,-)=0\) gives
\[
 T(D_j,D_i,-,-,-)=-T(P,\partial_{ij}P,-,-,-).
\]
Inserting \(D_k\) into the next slot gives zero, since \(T_1\) kills \(E_1\) in any slot. Differentiating that zero and using the identity gives
\[
 T_1(Q_{ij},Q_{kl},-,-)+T_1(Q_{ik},Q_{jl},-,-)+T_1(Q_{il},Q_{jk},-,-)=0.
\]
Setting \(k=i\) gives twice the pairing of \(Q_{ij},Q_{il}\), since \(Q_{ii}=0\). Each contraction in the last two slots is therefore totally isotropic on all the row spans. The corollary yields \(T_1=0\). Fixing four algebraic covectors now gives \(T=0\) by injectivity of \(B\) on algebraic vectors. Repeating after translation by any algebraic vector preserves the matching differences, projection equalities and derivative argument. Expanding against one covector and comparing the translation parameter gives all lower orders by polarization.

## L1. Coefficients and eight relations

Throughout L1–L2 the hypotheses are the saturated four-edge case above, on the same maximal lift. We use \(\dim_H\mathcal S=4\), the zero **left** kernel at degree two, \(B(v_i)=0\), and the duality in D2. All intersections below are on constant spaces over \(H\).

Set \(W=\ker M\) over \(H\), \(W_i=A_{i,H}\cap W\), \(V_i=\pi_i\mathcal S\subset W_i\) using component projection, and \(D=\sum_i V_i\). Write \(U\) for the \(H\)-span of all coefficients of a reduced polynomial basis of the **entire** \(N\), as in Section 9. A constant annihilator of \(U\) kills every \(\lambda_v\). Taking the residues with \(v\) constant at all nodes shows that it annihilates \(D\). Conversely a constant annihilator of \(D\) kills the \(\lambda_v\), thus \(N\) by duality, and every polynomial basis vector coefficient by coefficient. Hence \(D=U\). This also proves independence of the reduced basis used for \(U\).

Let \(m=\dim_H U\), \(b_i(U)=\dim_H(U\cap A_{i,H})\), \(b(U)=\sum_i b_i(U)\). Write \(Z_0(v)_i=z_i v_i\). The map
\[
 \mathcal S\oplus\mathcal S\longrightarrow
 \ker\left(\bigoplus_i V_i\xrightarrow{\ \sum\ }D\right),\qquad
 (v,w)\longmapsto v+Z_0 w
\]
is injective. Indeed if \(v=-Z_0w\), then \(\sum z_i^2w_i=-\sum z_i v_i=0\). Thus \(w\) lies in the zero left kernel of the degree-two map, and \(v=w=0\). These eight independent relations yield
\[
 m+8\le\sum_i\dim_H V_i\le b(U)\le m+F_0(m).
\]
Here \(U\) is a constant subspace, so the real load bound of Section 2 applies. As \(F_0(6)=7\), we have \(m\ge7\) and \(b(U)\ge15\). The order of inference matters. Eight relations first bound \(m\), then the load.

\clearpage

## L2. When the eight relations exhaust the kernel

Write \(\mathcal R(X)=\ker(\bigoplus_i X_i\to V_H)\) for summation and \(Y_i=D\cap A_{i,H}\). We have \(V_i\subseteq Y_i\subseteq W_i\), with \(\sum V_i=\sum Y_i=D\). The relevant chain, writing \(\iota\) for the map of L1, is
\[
 {\rm im}\,\iota\ \subseteq\ \mathcal R(V_\bullet)\
 \subseteq\ \mathcal R(Y_\bullet)\ \subseteq\ \mathcal R(W_\bullet).
\]
Put \(\eta=\dim_H W-\dim_H\sum W_i\). The four dimensions in order are
\[
 8,\qquad \sum_i\dim_H V_i-m,\qquad b(U)-m,\qquad 8+\eta .
\]
Here \(\sum\dim W_i=27-9=18\) and \(\dim W=12-2=10\). In particular nothing about the injection by itself rules out a positive excess over eight.

For clarity, any covector killing \(\sum W_i\) restricts on each \(A_i\) to a scalar multiple of \(B\). Conversely all such covectors kill the sum. This is an \(H\)-linear system and scalar extension preserves its rank. If \(\eta>0\), its real solutions include a covector \(C\) outside the two physical forms. Append the coordinate \(C\) to the sites. A matched difference in label \(i\) now has direction \((D_i^{\rm phys},c_i)\), where \(D_i^{\rm phys}=d_i/\beta(d_i)\) and \(C|_{A_i}=c_i B|_{A_i}\). The appended map has rank three, and the differences span its image by connectivity. The old planar witness, ignoring the added coordinate, still separates the distinct sites. No old coincidence of sites splits here, since the coefficient vectors agree at identical sites. This violates maximality for this very pattern. Hence \(\eta=0\).

The full summation kernel on \(\bigoplus W_i\) now has dimension eight, so our injection exhausts it. Every entry of any such relation belongs to the corresponding \(V_i\). For \(x\in D\cap A_{i,H}\) write \(x=\sum_j y_j\) with \(y_j\in V_j\). The tuple with \(i\)-entry \(x-y_i\) and other entries \(-y_j\) is a relation on the \(W_j\). Thus \(x-y_i\in V_i\), so \(D\cap A_{i,H}=V_i\). The kernel on the \(V_i\) also has dimension eight, proving
\[
 b(U)=\sum_i\dim_H V_i=m+8.
\]

For comparison, the original row estimate uses the fact that restriction to \(U_i\) factors through \(v_i\) in the skew formula. Hence \(h_i\le\dim_H V_i\). On any seven labels one can select four independent off-diagonal products. Counting their ends gives a sum of at least eight for the seven smallest \(h_i\). The next is at least two and the largest at least three by the triangle. This gives the earlier lower bound thirteen. It does not by itself exclude a six-space of load thirteen.

## R1. Residue rank and constant normals

We use D1–D3 here. Let \(N\subset V_L\) denote the annihilator of \(P\) and its first derivatives, of dimension four over \(L=H(t)\). Under D2 it is spanned over \(L\) by the four simple-pole vectors \(\lambda_v\) from any \(H\)-basis of \(\mathcal S\).

Take a reduced basis of \(N\cap V_H[t]\) over \(H[t]\), in the sense of Section 9. Put \(K=N\cap V_H\) and \(k=\dim_H K\). We give a short argument which avoids a case split over two or three constant basis vectors. Define the **linear map**
\[
 f:V_H\longrightarrow H^9,\qquad x\longmapsto ((\partial_j B)(x))_{j=1}^9 .
\]
The derivative is on \(B\) alone. The coefficient of \(t\) in \((\partial_j P)(x)\) shows that \(f\) kills \(K\). For a constant basis \(v^1,\ldots,v^4\) of stresses, use the matrix with columns \(f(\lambda_{v^a}(t))\). Its rank over \(L\) is at most \(4-k\) by duality, since \(K\otimes_H L\subset N\) still has dimension \(k\). For each fixed \(i\), multiply the matrix by \(t-z_i\) before evaluating there. The result has columns \((\Phi(v^a)_{ij})_j\). Their rank over \(H\) is precisely \(h_i\). Indeed the rank is unchanged on extension to \(L\), where invertible diagonal rescaling of the off-diagonal coordinates gives the pairing matrix on the \(Q_{ij}\), and both diagonal entries being compared vanish. Specialization of a regular matrix cannot increase rank. Consequently
\[
 3\le\max_i h_i\le 4-k,\qquad k\le1.
\]
For precision, left multiply the \(9\)-by-\(4\) residue matrix over \(L\) by the diagonal matrix with factors
\[
 c_{ij}(t)=-(z_i-z_j)/((t-z_i)(t-z_j))\quad(j\ne i), \qquad c_{ii}=1
\]
where the column index of the residue matrix is the stress label. D2 then identifies the resulting matrix over \(L\) with evaluation of the row products on a dual basis. The diagonal slot is zero on both sides. These factors are used for rank comparison over \(L\) only. At the node, the matrix \((t-z_i)f(\lambda_{v^a})\) is regular since the stresses have no \(t\)-dependence and all other denominators are units there. Every identically zero minor stays zero on evaluation. Thus the rank comparison is for **each** node separately.

It would be incorrect to add the ranks at different nodes. A single column \(e_1/(t-a)+e_2/(t-b)\) has generic rank one and two independent residues for \(a\ne b\). Also a change of rational basis may hide a residue or create a double pole. Differentiating \(1/(t-z_i)\) with respect to \(z_i\) would itself produce a double pole. The map used here applies already differentiated covectors to a vector, without differentiating that vector.

## R2. The fixed factor and the residual quadratic

Suppose \(C=T_2\ne0\). Its degree in \(t\) is at most two, while a cubic monomial in three moving generators costs at least three even with repetition. Thus \(k=1\), and every term contains the same constant basis vector \(l\ne0\). This covers in particular a linear moving vector used twice. Write \(C=lG\) with \(G\) a polynomial symmetric matrix supported in \(N\) of degree at most two. Since the quotient symmetric algebras are domains and distinct \(A_i\) meet in zero, \(G\) passes the quotient-zero tests at eight or more nodes.

Let \(h\) be its generic rank and \(d\) the degree sum of a reduced basis of its column space. The primitive-minor argument in Section 9 gives \(0\le d\le h\), total drop at most \(2h-2d\), and coefficient span of dimension at most \(h+d\). A nonzero passing node costs at least one hit and its rank costs at least half that rank in intersection dimension. For \(h=1,2\) the hit requirements are respectively \(6+2d,6+d\), exceeding the bounds \(1,3,5,7\) in dimensions one through four for the corresponding values of \(h+d\). For \(h=3\) each rank loss saves at most one from the full cost two, requiring load \(16-(6-2d)=10+2d\), above \(5,8,10,13\) in dimensions three through six.

If \(h=4\), the column space is \(N\), so \(m\le4+d\), \(b(U)\le12+d\) by the exact identity, and \(l\in U\). If \(l\) serves one node, the other eight cost at least
\[
 \frac{8\cdot4-(8-2d)}2=12+d
\]
and its own node contributes at least one more. If it serves none, the nine cost at least \(14+d\). Both contradict the upper bound. This proves \(C=0\).

**A check without the exact identity at rank four.** The eight-relation bound already gives \(7\le m\le4+d\). If \(d=3\), a total drop of at most two permits no zero among the eight tested matrices. When \(l\) serves a node there are nine hits and load at least sixteen in dimension seven. Equality in the bit bound would need three singleton bits and all three edges since there are seven faces and weight nine. Auxiliary bits or two bits of one label would lose a charge. Omitting the two largest intersections by the two physical relations on the restricted space, each of three remaining labels needs three charges. Nine hits would force load at least \(5\cdot3+4=19\). If \(l\) serves no node even the ordinary bound sixteen is exceeded. If \(d=4\), there is no rank drop. At a block of rank at most two, \(l\) cannot be in the block. Indeed \(N\subset W_L\) by the physical projection variations, and the line \(W_i\) of a plane cannot be killed by every first derivative of \(B\) by the ratio argument of Section 5. For a matching line \(W_i=0\). Thus the quadratic must serve that node, demanding two intersection dimensions in \(U\subset W\), where at most one is available. This check uses the F12 rank hypothesis.

## Linear controls for L1 and L2

The exact tests in dual39.py use two rational block arrays with the same nine nodes \(0,\ldots,8\), each having nine pairwise disjoint three-spaces and degree-one evaluation rank 23. In the first, degree-two rank 27 gives eight independent relations. In the second it is 26 and those relations have rank seven. The respective pairs \((\dim D,b(D))\) are \((8,16)\) and \((6,13)\). In general the kernel of the direct-sum map is isomorphic to \(\ker{\cal E}_2^\top\) by \(w\mapsto(-Z_0w,w)\). These examples test this linear implication only. Their rational projections do not satisfy the independent-node and algebraic-injectivity hypotheses and supply no signed configuration.


The span test in span_control.py varies one generator while keeping the evaluation ranks \(12,23,27\), pairwise disjoint blocks, \(\dim\mathcal S=4\), \(\dim {\rm im}\,\iota=8\) and \(m=8\). It works with rank words \(233333334\) and \(333333333\). In zero-based coordinates let \(W=\langle e_0,\ldots,e_9\rangle\). On the four groups \(0123,4567,0145,2368\), numbered \(g=0,\ldots,3\), include \(e_{2g}+i e_{2g+1}\) at each group member \(i\). Include \(e_8\) at label 7. At label 6 for the first word or 8 for the second, put \(p=e_1\) or \(p=e_2\), respectively, and use one extra generator. Complete each block with the vector in the test having last coordinates \((-i,1)\). The three outcomes are
\[
\begin{array}{c|ccc}
 \text{extra generator}& e_9&e_8+p&p\\ \hline
 \dim\sum W_i &10&9&9\\
 \dim\mathcal R(W_\bullet) &8&9&9\\
 b(D)-m&8&8&9
\end{array}
\]
Thus losing span can either leave equality intact or break it. This tests the linear sufficiency of the spanning step. The arrays have rational nodes and no assertion of geometric or derivative realizability.
