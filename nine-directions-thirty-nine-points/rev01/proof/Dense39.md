# Physical rank two in coefficient dimension at least fourteen

We work over the field of the derivative construction, with polynomial variable \(t\). The physical rank is two throughout. The finite test in dense39.py assigns the 2,203 raw rows with \(R\ge14\) to 2,254 decisions. Each surviving sorted pair of frequencies for the same label is distinguished. Absence of any permissible assignment counts once. The arguments apply to the actual derivative filtration of a single matched configuration.

## 1. Incidences after restoring the ordinary degrees

Let \(E_j\) be the span of all derivatives of \(P=A+tB\) through order \(j\), including \(P\). Denote the positive-degree products in \(E_j/E_{j-1}\) by \(D_i,Q_{ij},C_{ijk},H_{ijkl}\) in degrees one through four. A relation in any degree remains a relation after appending a slot modulo the next lower filtration term, by differentiation. Thus the products are symmetric and multilinear in the first classes. In the absence of first auxiliary classes, the nine slope classes have precisely two relations, normalized by rescaling the labels to have coefficients \(1,z_i\). Every seven form a basis. All assertions of vanishing and dimension are unaffected by these rescalings.

Write \(q,e_0,f_0,t_0,g_0,b_0\) for the bit profile and its slack. In the original priority order the seven nonomitted slopes are compulsory. A bit of an auxiliary parameter can be deleted at the cost of its frequency. Frequencies of bits of the same slope can be combined by addition, even though common appearances can actually pay only once. The final sum of positive excesses over the seven smallest ranks must fit the remaining slack. Both lists may be sorted by the two-term exchange inequality. These are necessary tests also on the five-face lower bounds, since decreasing frequencies can only reduce the costs. The recursion tries every deletion and pair combination up to equality of the numerical frequencies. It discards a sum exceeding the largest cap plus the current slack because that group can neither be paid for nor deleted. This gives **M**, 1,278 empty searches.

All remaining cases have \(q=7\) or 8, no five-face and no auxiliary bit in any feasible assignment. In particular \(E_1\) has dimension eight. When \(q=8\), the extra bit is necessarily the second bit of one slope \(i\), by ordinary downward closure. Its frequency is the smaller \(u\) of the two combined numbers, possibly tied. On each fibre of the other exponents the available powers of that slope form an initial segment starting at zero, with maximum at most three. This gives the frequency comparison. When \(u=1\), only the square is added to the ordinary count, so \(e=e_0+1,\ f=f_0\), with ordinary slack \(b=b_0+1\). For seven bits, ordinary and binary counts coincide.

Here is a useful freedom in the determinant estimate. **After the degree dimensions are known, select any independent monomial basis in each degree quotient**, including any prescribed independent subcollection there. No downward closure of this new basis is required. For this determinant take the original unscaled derivative columns, since multiplying individual classes by nonzero scalars does not affect independence. The determinant has degree at most \(R\). At a node all columns avoiding the corresponding slope vanish on its matching space. Consequently the sum of (ordinary degree minus number of distinct labels) over the chosen monomials, plus the sum of positive excesses of their distinct incidences over the corresponding caps, is at most
\[
 b=\sum_{j\ge1}j\dim(E_j/E_{j-1})-(S-R).
\]
This holds with every choice of seven first basis labels, and higher products may use any of the nine labels. A nonzero product forces all its divisors to be nonzero in their degrees. Thus if \(b\le2\) all repeated quartics vanish, as a repeated quartic and its repeated cubic and square divisors would spend at least three. Likewise repeated cubics vanish if \(b\le1\), and the squares span dimension at most one at that slack, zero if \(b=0\). Writing \(h_i,g_i\) for the dimensions of the quadratic and cubic row spans at label \(i\), we have
\[
 1+h_i+g_i\le a_i+b.
\]
Indeed we can extend row bases to full degree bases and include \(i\) in order one. Each additional nonzero degree row costs at least one more incidence.

## 2. Small scalar tests and all quartic cases

A square-free scalar tensor of degree \(d\) on \(m\) labels has one entry on each \(d\)-set. For every \((d-1)\)-set impose the two equations summing extensions with weights \(1,z_i\). The following are exact specialization checks at the first \(m\) entries of \(0,1,\ldots,8\) modulo 1009 and of \(1,7,11,12,15,18,21,31,40\) modulo 1013.

| Labels | Degree | Columns | Rank | Additional checks for a kernel generator |
|---:|---:|---:|---:|:---|
| 4 | 2 | 6 | 6 | |
| 5 | 2 | 10 | 9 | Matrix rank 3 and all ten entries nonzero |
| 6 | 3 | 20 | 20 | |
| 7 | 3 | 35 | 34 | |
| 9 | 4 | 126 | 125 | Single and double flattening ranks 7 and 15, fixed-label single flattening ranks at least 5 |

The independent integer check uses the corresponding prefixes of \(2,5,6,9,13,22,34,41,56\), with exact elimination after clearing contents. A nonzero minor certifies a nonzero integer polynomial, hence persists at independent nodes. In each corank-one calculation solve the pivot equations with the free coordinate one. If an actual kernel exists it is generated by this rational vector, and its specialization is exactly the tested vector. This proves the indicated lower bounds and nonvanishings at the independent nodes. In particular a scalar cubic needs seven labels and a scalar quadratic needs five.

A square-free vector-valued quartic therefore spans at most one dimension. If nonzero it requires \(f\ge7,\ e\ge15\) by the flattenings, since appending slots factors through the lower products. At each fixed label the matrix with rows \(j\) and columns \(\{k,l\}\) has entries \(H_{ijkl}\) after scalar projection. Its rank is bounded by both \(h_i\) and \(g_i\) through \(Q_{ij}\) and \(C_{ikl}\). Thus every cap plus slack must be at least \(1+5+5+1=12\). The cases with ordinary slack at most two fail one of the dimension tests (**Q**, 264) or this last test (**Q12**, one).

There is a separate argument for a merger with \(u<8\). No binary four-face can contain the higher bit, since it would force eight appearances. The \(t_0\) original four-faces therefore supply independent square-free quartic products. In the original basis the total loss from repetitions is at least \(b-b_0\), since distinct incidences are bounded by bit counts. Keep every selected repeated product in its respective degree. The span of all repeated quartics can exceed the span of the selected repeated quartics by at most \(b_0\) dimensions. Otherwise extend the latter by independent repeated quartics, replacing that many square-free ones, and use the arbitrary basis estimate. The quotient by all repeated quartics thus has dimension at least \(t_0-b_0\) and is square-free. This excludes \(t_0-b_0\ge2\) (**QM**, 55). When \(t_0>0,\ b_0=0,\ e_0+1<15\), the same quotient is nonzero but \(e\le e_0+1\), again impossible (**QE**, 39). This covers joint bit appearances as well as disjoint ones.

## 3. A fourth-moment argument with at most one cubic increment

In **T** (293 decisions) there are no fourth products, \(f\le1,\ e\le8,\ b\le1,\ R\le17\). We prove the fourth-moment identity here. Write \(T\) for the signed fourth moment on the algebraic coefficient coordinates. All its evaluations vanish on four covectors killing the same matching space. A derivative of \(P\) in a multi-index \(I\), multiplied by \(\prod_{i\in\operatorname{supp} I}(t-z_i)\) over its distinct slope labels, kills the appropriate matching space at every node. Its degree is at most \(1+|I|\). A product of four such columns of total order at most four therefore gives a polynomial of degree at most eight with nine roots. After canceling the multipliers this proves
\[
 T(P,P,E_2,E_2)=0.
\]
In particular the symmetric matrix \(T(P,P,-,-)\) has rank at most \(2f\le2\).

We recall the polynomial rank estimate used here. For a polynomial symmetric matrix of degree at most \(m\) and generic rank \(h\), choose a basis of the saturated polynomial module of its generic image minimizing total degree \(d\). The leading vectors are independent by polynomial elimination. Its exterior product \(p\) is primitive since the saturated module is a summand over the polynomial ring in one variable. The matrix of maximal minors is a polynomial multiple of \(pp^\top\) by rank one, symmetry and primitivity. Consequently \(2d\le mh\), the sum of rank drops at distinct nodes is at most \(mh-2d\) by constant row operations there, and the column coefficient span has dimension at most \(h+d\). At a node where the matrix vanishes on quotient by \(A_i\), its rank is at most twice the intersection dimension of this span with \(A_i\). This follows by putting the intersection first in a basis, leaving a zero diagonal block on the complement.

For the preceding degree-two matrix, any positive \(h\le2\) would require load at least \(\lceil(7h+2d)/2\rceil\) in dimension at most \(h+d\), exceeding \(L(h+d)\) for \(0\le d\le h\), where \(L(u)=u+\sum_{j<u}\operatorname{popcount}(j)\). Hence the matrix is zero. Now the symmetric cubic
\[
 W=T(P,-,-,-)
\]
kills \(E_1\) in every slot by differentiation. With unscaled first derivatives denoted here by \(D_i\), differentiating once more gives
\(T(D_i,D_j,-,-)=-W(Q_{ij},-,-)\). Thus \(T(D_i,D_j,D_k,-)=0\). Differentiating the latter equality gives
\[
 W(Q_{ij},Q_{kl},-)+W(Q_{ik},Q_{jl},-)+W(Q_{il},Q_{jk},-)=0.
\]
The identity is homogeneous in the labels and survives the diagonal rescaling.

We claim \(W(E_2,E_2,E_2)=0\). First suppose the squares are killed in this restriction. The array \(W(Q_{ij},Q_{kl},Q_{mn})\) then vanishes on every repeated label, by the displayed identity applied also across two pairs. If a nonzero entry exists, restrict to its six labels. Join two labels when their pair occurs in a nonzero entry there. Each vertex has at least three neighbors, since pairing it with its current mate and successively swapping with each of the other two pairs forces a neighbor in each. The matrix of one pair versus two pairs has disjoint column supports for different nonzero rows, since each column determines the complementary pair. Its rank is therefore at least nine, contradicting factorization through the \(e\)-space.

For the possible one-dimensional span of squares, let \(\gamma\) generate it. If \(W(\gamma,Q_{jk},Q_{lm})\) is nonzero as an array, it is square-free in the four labels. Indeed the identity implies \(W(Q_{ii},Q_{ii},-)=W(Q_{ii},Q_{ij},-)=0\), hence two square factors vanish, and a repeated label across pairs reduces to a square factor. This four-label array also avoids every label \(i\) with \(Q_{ii}\ne0\). Fix a nonzero pair slice. It requires five further labels by the quadratic test. Thus at most two labels have nonzero square. Use seven basis labels avoiding those, which generate the entire second quotient by slot appending. The same six-label contradiction applies. If the array was zero the first argument already applied. This proves the claim.

If \(f=0\) we have \(W=0\). For \(f=1\), assume \(W\ne0\). It vanishes as a cubic on a hyperplane over the rational function field in \(t\). It factors into a linear and a quadratic form. By clearing denominators and using primitivity over the polynomial ring we have a polynomial factorization, absorbing any content into a factor. Degrees in \(t\) add, so at least one factor is constant in \(t\). The generic support of \(W\) has dimension at most \(R-8\le9\), since \(E_1\) annihilates it. The support of each factor is contained in this support, as degrees in any complementary variable add. At every node one factor vanishes in the quotient by \(A_i\), since a symmetric algebra is a domain.

If the quadratic is constant, a nonzero vector pencil of degree at most one can hit at most three nodes, counting zero evaluations. Indeed with independent coefficients use \(L(2)=3\), and with dependent coefficients at most one evaluation is zero and at most one other lies on the fixed line in a matching space. Thus the constant quadratic of rank \(1\le h\le9\) requires load at least \(6\lceil h/2\rceil>L(h)\), impossible. Otherwise the linear factor is constant, and the quadratic pencil must vanish in the quotients at eight or more nodes. Select eight. Applying the polynomial rank estimate with \(m=1\), generic rank \(1\le h\le9\) and \(0\le2d\le h\), the required load is at least
\[
 \max\{\lceil(7h+2d)/2\rceil,\ 8\lceil h/2\rceil-h+2d\}.
\]
The second term uses that one rank drop can save at most one required dimension. Comparison with \(L(h+d)\) leaves only \(h=8,d=4\), requiring equality at 32 in dimension twelve and eight intersections of four with no others.

This equality is impossible. Transfer a witnessing twelve-space to algebraic coordinates by the real closed field argument for the load bound, retaining all intersection dimensions. Its restricted determinant needs at least twenty charges. With at most four bits there are at most four contributing slopes and each pays at most four. With at least five bits the twelve faces cannot include a four-face. With \(q+e_0+f_0=11,\ q\ge5\), a triangle needs three edges, and two need at least five, so \(q+2e_0+3f_0<20\). This contradiction proves \(W=0\). In particular \(T(B,-,-,-)=0\), and injectivity of \(B\) on algebraic vectors gives \(T=0\). The proof applies after any common algebraic translation, giving all lower identities by coefficients.

For the final scalar test at actual mass 39 put \(T_0=9R-2S,\ c=T_0/270,\ E=R-T_0c\), and \(U=(R-30c)(R+9c)/39-E\). The fourth-moment trace comparison requires \(U\le c\sqrt{39E}\). On every T decision the exact tests give \(E\ge0,\ U>0,\ U^2>39Ec^2\). We do not use this comparison at \((14,34)\).

## 4. Two small exceptional readings

For a scalar square-free cubic obeying the two relations, a nonzero label slice of rank at most two has rank exactly two. In the basis of a nonzero off-diagonal pair its isotropic vectors lie on two axes. Its graph after dropping isolates is complete bipartite, with parts \(X,Y\) of size at least three each by the two relations. Suppose the labels of such a slice and two neighbors \(x\in X,y\in Y\) all have slices of rank two. In the slice at \(x\) all of \(Y\) are opposite the original label, hence the common vector for \(x,y\) is zero throughout \(Y\). Similarly it is zero on \(X\). Its nonzero support has at least three positions outside \(X\cup Y\), so the cubic requires nine active labels.

At \((14,34)\), **C14** (44 decisions), \(f=1,\ b=0\). An active label needs \(a_i\ge4\) by the quadratic slice rank and row bound. Either there are fewer than seven such labels or at least one label is inactive and at most two caps exceed four. In the latter case any active label of cap four has slice rank two, since its quadratic row maps onto the scalar slice rows by appending a slot. Both parts have a neighbor of cap four, so the preceding argument gives nine active labels, a contradiction.

For **B2** (seven decisions), the higher bit has frequency two with \(b_0=0\), \(f_0=1,\ t_0=0\). It cannot occur with its own low bit because a joint appearance wastes a bit incidence. Its singleton is an ordinary square, its only further occurrence an edge giving a mixed repeated cubic. The ordinary counts are \(e=e_0,\ f=2,\ b=2\). Write \(i\) for the repeated label and \(j\) for the other. Here \(a_i\le4\) because the original seven retained labels have caps at most four. The cube is zero since its square divisor and the cube together would cost three repetitions. Therefore \(Q_{ii},Q_{ij}\) are independent by appending \(i\) and using \(C_{iij}\ne0\). Include \(Q_{ii}\) and \(C_{iij}\) in bases of the respective rows and extend. Both losses are spent, so \(1+h_i+g_i\le a_i\), forcing \(g_i=1\).

Project the cubic target off this row line. The resulting nonzero scalar cubic is zero at \(i\) and is square-free, since another independent repeated cubic would spend a further loss. Its product map by appending a slot kills \(Q_{ii}\). At any other active label \(k\) select a basis of its quadratic row modulo \(\langle Q_{ii}\rangle\), in addition to \(Q_{ii}\), and a cubic representative through \(k\) independent of \(C_{iij}\), in addition to the latter. Include \(k\) among the seven first labels. With no losses available the scalar slice has rank at most \(a_k-2\). There is at most one cap above four, so the bipartite argument again forces nine active labels, impossible.

## 5. Geometry of the cubic rows

For the remaining cases \(b\le1\), with no higher products. Let \(G\) be the \(f\)-dimensional cubic value space and \(L_i\subseteq G\) the row image at \(i\). Write
\[
 g_i=\dim L_i,\qquad
 p_{ij}=\dim\langle C_{ijk}:k\rangle .
\]
The seven- and six-label scalar tests give
\[
 \dim(L_i+L_j)\ge f-1,\qquad L_i+L_j+L_k=G
\]
for distinct labels. Indeed a functional vanishing on the displayed images gives a scalar cubic on the remaining labels, and this assignment of functionals is injective. Also \(3f\le\sum_{i\in J}g_i\) for every seven-set \(J\), by selecting an independent cubic basis on those labels and counting incidences.

On the span of \(v_j=Q_{ij}\) the symmetric bilinear rule \(B_i(v_j,v_k)=C_{ijk}\) is well defined by slot appending and symmetry. All generators have zero square under this rule, so \(g_i\le\binom{h_i}{2}\) using a basis of generators. Equality \(h_i=g_i=3\) is impossible. In such a basis the three off-diagonal images would be independent, forcing each nonzero generator onto an axis. Each axis needs at least three occurrences among the eight neighbors by the two direction relations on \(Q_{ij}\). Here if a square \(Q_{ii}\) is nonzero, it belongs to the radical of \(B_i\) because the cubic is square-free, whereas the three independent off-diagonal images give zero radical.

We next give lower bounds on the number of partners \(j\) at a fixed \(i\).

* For \(g_i=1\) there are at least five \(j\) with \(p_{ij}=1\), by the scalar quadratic test.
* For \(g_i=2\) at least two have \(p_{ij}\ge2\). For \(g_i\ge3\) at least three have \(p_{ij}\ge2\). To prove these assertions call the rows with \(p_{ij}\ge2\) exceptional in the symmetric eight-label array \(C_{i,-,-}\). The remaining nonzero rows group by their image line. Entries between different groups vanish. With \(s\le2\) exceptions each group has size at least \(4-s\) because a nonzero row needs three neighbors. The group lines span the full target \(L_i\), since even the entry between two exceptions is determined by the row sum relation. With \(s\le1\) at most two groups fit. If two are needed, killing either line by a scalar functional leaves a nonzero scalar quadratic supported on the other group and the exceptions, requiring at least five labels. This would need at least \(10-s>8\) labels. With two exceptions and dimension at least three, there must be exactly three groups of two with independent lines. Killing two group lines leaves support at most four, again impossible.
* If \(g_i=2,h_i=3\), there are at least three partners with \(p_{ij}=2\). The radical is zero since a nonzero radical would leave at most two dimensions and thus at most one independent off-diagonal image in a basis of isotropic generators. In particular \(v_i=0\). In a generator basis the linear map from the three off-diagonal coordinates to the two-dimensional target has a kernel line. For every generator \((x,y,z)\), the vector \((xy,xz,yz)\) lies on this line or is zero. If only axes occur, three occurrences per axis are impossible. If some generator has all coordinates nonzero, that line has all coordinates nonzero, and every non-axial generator is proportional to this one. Each of the four possible directions has contraction rank two. At an axis this follows from independence of its two off-diagonal images, and at the fourth point it follows by taking that vector and two axes as a new basis. At least three partners result. Otherwise a generator has exactly two nonzero coordinates, so after permutation the kernel is the first coordinate line. All generators lie in the plane \(z=0\) or on the complementary axis. The array is zero within either part and nonzero on all cross pairs of nonzero generators. The axis vertices have contraction rank two, the plane vertices rank one. There are at least three axis vertices by the two relations.

For **P** (107 decisions), the finite bound starts with the largest possible \(g_i\le f\) using \(1+h_i+g_i\le a_i+b\) and the preceding quadratic dimension restrictions. For every candidate positive value \(g\) at \(i\), the partners must meet the following lower bounds.

| Candidate | Required partners | Each partner dimension | Sum for any two partners |
|---|---:|---:|---:|
| \(1\) | 5 | \(f-1\) | \(f+1\) |
| \(2\) | 2, or 3 if \(a_i+b=6\) | \(f-1\) | \(f+2\) |
| \(g\ge3\) | 3 | \(f+1-g\) | \(f+4-g\) |

Indeed each partner intersects \(L_i\) in dimension at least one in the first case and two otherwise. Apply the two-image and three-image bounds above. For \(g=2,\ a_i+b=6\) we necessarily have \(h_i=3\). Use the largest available upper bounds for the required number of partners. Decrease the candidate maximum if this fails, iterating to stability. Finally test the sums on the smallest two, three and seven upper bounds against \(f-1,f,3f\) respectively. Every P case fails. The sole **P5** decision has \(f=5,b=1\), caps \(666677788\), and final bounds \(222233344\). The first four dimensions must be exactly two by the two-image bound. Each of those planes needs two containing partners of dimension at least four, necessarily the same two labels. Thus three planes lie in one proper four-space, contradicting the three-image bound.

## 6. The two-dimensional cubic target

Suppose \(f=2\). Call a row high if \(g_i=2\). Its cap plus slack is at least six. Any particular nonzero row line can occur at most twice by the three-image bound. Thus a one-dimensional row requires at least four high neighbors among the five or more partners. There are at least seven active labels. This proves **L** (79 decisions) when fewer than four caps can support a high.

For **L+** (16 decisions) \(b=1\) and at most one cap is at least six. There must be a high \(i\) of cap five. It has \(h_i=3\) and a partner \(j\) with \(p_{ij}=2\) also of cap five, hence \(h_j=3\). Their quadratic row spans intersect precisely on \(\langle Q_{ij}\rangle\). In fact appending \(j\) has rank two on the first row and kills the second by square-freeness. The common product is nonzero. We can therefore select both quadratic row bases simultaneously sharing this one product. Select the two cubic basis products through the common pair and include both first labels. Each label now needs six incidences, wasting two in total against their two caps of five, impossible.

For **L6** (70 decisions) \(b=0\), at most five caps are at least six, all equal to six. Each high has \(h_i=3\) and at most four other high neighbors. In the basis analysis above, the case of a non-axial generator with all coordinates nonzero would give only high neighbors. That slice has at least five nonzero neighbors by scalar projection, so this is impossible. In the plane and axis case all non-high neighbors are in the plane, and the slice is zero on pairs of them. A triple of three non-high labels also vanishes, since a nonzero value would place all three row images on the same line, contradicting the three-image bound. Consequently two non-high labels never occur together in a nonzero triple. A nonzero one-dimensional row exists and requires five highs. All five available labels are therefore high. Each active non-high has a scalar slice on those five with every pair nonzero by Section 2. In the slice at any high, the other four highs are thus on the axis opposite an active non-high, and triples of highs vanish.

The scalar slice on the five highs is unique up to scale. Write its matrix as \(U\) and
\[
 C_{ijx}=U_{ij}w_x
\]
for highs \(i,j\) and non-highs \(x\), allowing \(w_x=0\). The \(w_x\) span the plane. At each high the map \(Q_{ij}\mapsto(C_{ijk})_k\), defined on its quadratic row, is injective by the zero radical above. Therefore all products between highs span a single line, by proportionality in each row and the nonzero entries between all highs. Choose two non-highs with independent \(w_x\). Every product between a high and a non-high is a linear combination of the corresponding two products at that high by the same injectivity. The quadratic rows at the two chosen labels have dimension at most three by \(1+h_x+1\le a_x\le5\). The five highs and these two others span the first classes. Their remaining mutual product is zero because its cubic vector is zero and the map on either chosen row is injective, by scalar slice rank three on five labels. Squares vanish. This gives \(e\le1+3+3=7\), whereas the five-high cases have \(e\ge8\). This finishes the physical rank-two cover in the stated range.
