# The statement and the proof plan

**Theorem.** There is a nonempty Zariski open set of real nine-by-two matrices separating all planar real multisets of size at most 39 simultaneously. One list of integer rows with this property is
\[
 (1,0),\quad (0,1),\quad (1,1),\qquad
 (1,2^{77\cdot39^j})\qquad(0\le j\le5).
\]
Each row returns the multiset of scalar products with that row. Reports preserve multiplicity and carry no links between rows. Thus the minimum number of fixed rows at size 39 is nine, using the eight-row obstruction at 30 and common padding from D37 Theorem 2. The lower bound is separate from the separation proof.

**Induction and status.** Read D37 Part IV S4 at mass 34 with the published corrigendum v1.0. Section 15 gives the replacement and a separate stress argument. Both original editions are preserved. This preprint is unrefereed. Section 14 explains the scope of the checks.

The proof uses the two bound editions, including their small-order results and finite classifications. The endpoint argument, the repair and the specialization are given here. All finite inputs are available offline. The tests cannot certify the ordinary implications.

## Where the argument changes

Among the previous scalar exits with first-order codimension bounded by five, the centered fourth-moment inequality fails to exclude two more pairs of coefficient dimension and total block rank. At \((10,20)\) a fifth moment still descends in three normal dimensions. At \((12,27)\) the analogous argument encounters **four** normal dimensions. We identify the quadratic derivative quotient with the dual of a stress space by a polynomial determinant of exact degree 27. A triangle in a projective plane would require 24 incidences and allows at most 22. This excludes nine blocks of rank three. It also kills certain bilinear forms for the other words, where eight independent stress relations force load at least fifteen. We sharpen this to an exact formula. A residue rank bound leaves at most one constant normal, so a single fixed-factor argument treats the cubic.

At physical rank three a least detecting derivative gives injectivity using only three independent coordinate forms of the stress equations. At physical rank two in large coefficient dimension a rescaled derivative vanishing test and a differentiated identity replace a codimension assumption. We track the dimensions of partner rows of the cubic tensor and allow every feasible relabelling of the binary exponents. No abstract tensor satisfying only some of these tests constitutes a collision. A collision must give the signed arrays, all nine matching spaces, and the actual derivatives at the same independent slopes.

The endpoint is odd. A partition into pairs of layers of equal mass is immediately impossible. In contrast, three rank-one directions in a plane now permit thirteen minimal layers numerically. We have to rule out a class of three of these layers using their plane geometry. In the three-block argument the new possibility of a layer of mass nine also requires a separate analysis. Throughout, the bound counts occurrences on one side. Unrestricted real weights would invalidate the layer costs.

\clearpage

## Disjoint cover

The finite part records zero-based raw indices. A reading is a distinct decision in this proof. Repeated numerical frequencies resulting in the same test are grouped. A uniform argument, including an empty assignment search, counts once. The two endpoint proofs need different readings of some common raw rows.

| Exit family | Raw rows | Readings |
|:--|--:|--:|
| Stress and scalar, physical rank three, \(R\ge11\) or \((10,22)\) | 2,364 | 2,365 |
| Physical rank two, \(R\ge14\) | 2,203 | 2,254 |
| Low dimensions and remaining line cases | 156 | 156 |
| Fourth moment and scalar at rank two (G) | 119 | 119 |
| Short cubic and triangle (C) | 24 | 24 |
| Fifth moment and three blocks (F10 and F11) | 179 | 179 |
| Incidence and fifth moment (I12 and F12) | 60 | 60 |
| Total | 5,105 | 5,157 |

Stress takes precedence over eleven overlapping line cases. The low tests apply to 167 rows in isolation. The dense tests have a separate domain. Among the 5,105 indices, 5,065 have one reading, 30 have two, eight have three, and two have four. All 1,441 D38 raw rows occur. Their 1,452 earlier readings are mapped by full raw key to the corresponding indices, now handled by 1,443 decisions. The remaining 3,664 indices take 3,714 decisions. An earlier decision is never imported on the strength of its index.

## Guide to the proof and certificate

Sections 2 and 3 give the necessary conditions. The coefficient dimension \(R\) is measured over the real algebraic numbers, and \(r\) is the dimension of the physical lift. The total \(S\) is the sum of the nine matching-space dimensions. On any retained row the first-order codimension is bounded by \(R+r-10\). This bound may greatly exceed five.

Section 4 treats the fourth moment and the trace inequality. Sections 5 and 6 address the two large families. Sections 7 and 8 give the low-rank arguments. Sections 9 and 10 prove fifth-moment vanishing in their indicated domains. Section 11 gives the resulting six-layer contradiction and Section 12 provides the small direct triples. Sections 13 and 14 check the interfaces and specialize the list. Section 15 belongs logically before the cancellation in Section 2.

For a numerical record, find its index in the raw ledger and follow **all** its entries in the reading table. At index 348 the combinations of bit frequencies \(1+1,1+2,2+2\) require two fourth-moment tests and a separate repeated-cubic argument. Index 3410 has a square and a mixed reading. Each uses the same rank word, but its ordinary cubic dimension can change. This is why row counts alone cannot certify the cover.

# A single coefficient configuration

Take \(F\) to be the real algebraic numbers. Fix any nine real slopes \(s_i\) algebraically independent over \(F\) and rows \((1,s_i)\). Use D38 Rev01 with the upstream correction in Section 15. Its through-38 argument is at the **same** independent slopes before any integer specialization. The integer witness alone would not supply this input. At these same input slopes \(s\), cancel common occurrences with multiplicity and choose any bijections within the tied fibres. A nonempty connected component of the nine matchings is balanced and is itself a disjoint-support counterexample. Therefore it must have mass 39 per sign. No other component or cancelled occurrence remains.

As in D37 §1, fix this labelled pattern. A lift has nonzero matched differences along one line \(d_i\) per matching, with these lines spanning the physical space. Require a projection to an admissible independent-slope plane separating the distinct sites. The pattern retains its labels and matchings. Coordinates, same-sign ties and the witnessing independent slopes may vary in this maximization. Take maximal possible dimension \(r\) among such lifts of the pattern and use one realizing configuration throughout. Existence starts with the given plane and \(r\le9\). D37 Part II P2–P4 and P11 give a cost of at least 45 at physical dimension at least four. For six directions P11 gives nine. We use the strengthened six-direction cost ten from the separate subsystem calculation in Part VI P7.2. In dimension three a physical pencil of six, seven or eight directions costs respectively at least \(4\cdot10,3\cdot14,2\cdot21\), since its occupied layers retain those matchings and the outside directions force the stated numbers of layers. Thus \(r=2,3\) and each pencil at rank three has at most five directions. These inequalities remain strict at 39.

We use the following small-order inputs from the supplied editions. P3 gives at least \(h+1\) layers for \(h\) distinct outside lines transverse to a hyperplane with finite signed matching data. P4 is the chamber bound on \(p\) lines spanning \(s\) dimensions, at least \((p-s+2)2^{s-2}\) per sign. P11 gives the small-order bounds in the enumeration table. A component of a subcollection has lift rank at least the dimension of its lines. In particular four directions cost five, five cost six, and five lines spanning three dimensions cost nine. D37 Part III E6 classifies five-direction collisions of mass six up to labels by the six arrays supplied there, each with distinct observations in each row. Part V N3 excludes a mass-seven collision with at most five observations in a row. These uses do not change any endpoint of the small-order statements.

## Two elementary bounds on layers

For P3 take a hyperplane and write the outside directions as \((w_j,1)\). If the number \(a\) of occupied parallel layers at distinct heights \(h_l\) is at most the number of outside directions, use any \(a\) of those directions. Take a linear functional \(\xi\) on the hyperplane separating the \(w_j\) and separating distinct sites within each layer. Let \(F_l(t)\) be the finite sum of \(e^{t\xi(x)}\) over the layer with its signed multiplicities, using sites \((x,h_l)\). Every \(F_l\) is nonzero for all large positive \(t\) by its unique dominant term. Matching along the outside directions gives
\[
 \sum_l e^{-t\xi(w_j)h_l} F_l(t)=0
\]
for each of the chosen directions. Strict rearrangement gives a unique highest exponential in the determinant, a contradiction. This proof applies equally in a subcollection of layers closed under the selected matchings.

For P4 each chamber cut out by the dual hyperplanes perpendicular to the directions supplies a distinct exposed site. Indeed functionals with the same unique maximizer retain it along their joining segment. Crossing a wall would tie it with its matched partner. In dimension \(s\), the first \(s\) independent directions give \(2^s\) chambers, and each additional hyperplane cuts at least \(2^{s-1}\) chambers since the restricted arrangement has full rank. Dividing the resulting site count by two gives the stated per-sign bound.

## Coordinates, derivatives and the determinant

Translate a lifted site to zero. Let \(V=F^R\) be the space in a basis of the \(F\)-span of the sites, \(M\) the resulting physical map and \(A_i\) the \(F\)-spans of the actual matched differences. They span by connectivity, and their pairwise intersections are zero by injectivity of \(M\) on algebraic vectors. They remain disjoint after scalar extension. Write \(a_i=\dim A_i,\ S=\sum a_i\). Sort the dimensions only for numerical comparisons. Choose fresh generic physical projection forms \(\alpha,\beta\). Put
\[
 A=\alpha M,\quad B=\beta M,\quad P(t)=A+tB,\quad z_i=-\alpha(d_i)/\beta(d_i).
\]
The nodes \(z\) of this one realizing lift need not be the original \(s\). This \(z\) is the common base tuple. Section 8 allows formal variation of the projection on this very lift, as detailed in H0. The two new forms are chosen with independent coordinates over the lift field. The new slopes are independent, since an admissible projection of the maximizing lift witnesses every required nonzero polynomial condition. Genericity makes \(B\) injective on algebraic vectors. We have \(P(z_i)|_{A_i}=0\). Use slope partials and the remaining, auxiliary, partials for a transcendence basis of the finitely generated lift and projection field over \(F\). They extend uniquely in characteristic zero with \(t\) fixed. Their common constants are \(F\), or \(F(t)\) with \(t\) adjoined, by changing the basis to contain any transcendental constant candidate and using normalized rational functions.

On every algebraic \(u\)-space all iterated derivatives span the dual over the extended field with \(t\) adjoined. Otherwise their stable span normalized by a pivot minor has constant coordinates, by differentiation. A nonzero annihilator over \(F(t)\) would contradict injectivity of \(B\) on the leading coefficient after clearing denominators. Select independent columns by increasing total degree with an additive lexicographic priority. Differentiating a dependence shows that successors of a discarded index are discarded. Thus the selected indices form a lower ideal. Relations descend to subsequent degree quotients after appending slots by the same differentiation. This yields symmetric multilinear products on the first classes.

On the full space the slope classes modulo the original and the auxiliary derivatives have dimension \(p=9-r\). Here is the maximality argument from D37 §3. Variations \((-t\gamma,\gamma)\) of the two projection forms kill \(P\) and give relations with columns proportional to \((t-z_i)d_i/\beta(d_i)\). Conversely replace the polynomial argument in any first-order relation by \(T\), freezing its coefficients. The resulting covector is \((T-t)C\). Evaluation on \(A_i\) at \(T=z_i\) makes \(C\) proportional to \(B\) there and determines the slope coefficient. Covectors with these restrictions lie in the span of the physical forms. Otherwise, solving the linear conditions over the reals, an extra real one gives another coordinate on the sites, preserving all matching directions up to adding their predetermined extra component. The resulting directions span the larger dimension since the matched differences span \(V\), and the old projection still works. This contradicts maximality. Equivalently, the annihilator of the sum of the \(W_i\) is precisely the real span of the physical covectors. Thus \(\sum_i W_i=W=\ker M\), where \(W_i=A_i\cap W=\ker(B|_{A_i})\) after scalar extension. Thus any physical basis can be omitted by giving auxiliaries priority and its slopes last priority in order one. The projection relations persist on restriction. At physical rank two the two slope relations can be normalized to \(1,z\) by diagonal scaling.

For \(b_i=\dim(U\cap A_i)\) and \(e_i\) selected columns involving label \(i\), the determinant on \(U\) has degree at most \(u\). Columns avoiding \(i\) vanish on the intersection at \(z_i\). Constant row operations there show vanishing to order at least \(b_i-\min(b_i,e_i)\). Hence
\[
 \sum b_i-u\le\sum\min(b_i,e_i).
\]
Encode each exponent by its binary digits. The resulting family is closed under subsets and its total incidence is at most \(F_0(u)=\sum_{j<u}\operatorname{popcount}(j)\) by splitting at a bit and using \(F_0(a+b)\ge F_0(a)+F_0(b)+\min(a,b)\) (P7, or the two parity recurrences). This proves the load bound \(L(u)=u+F_0(u)\). It holds for real spaces by real closed field transfer of the basis and concatenated rank conditions. Hits mean nonzero intersections. A four-space with at least five hits has load at most seven. Equality at eight would require the complete binary square and two different nonomitted labels each paying twice. Omitting the two largest intersections gives four ranks of at least two, incompatible with a fifth hit.

The first signed moment belongs to every matching block. It is zero. The 78 occurrences have an affine dependence with coefficients \(+1,-1\) by this first identity, so their affine span has dimension at most 76. The centered second moment also vanishes. If nonzero, its image of dimension \(u\le76\) would intersect each block in at least \(u/2\) dimensions by total isotropy on quotienting a nondegenerate symmetric form. This contradicts \(2F_0(u)<7u\) throughout that range. The centered arrays therefore have common positive definite column Gram matrix by spanning. Whiten them to \(39\)-by-\(R\) arrays \(X,Y\) with orthonormal columns perpendicular to constants. In particular \(R\le38\).

Write \(P_i\) for matching permutation matrices, disjoint in support since a repeated opposite pair would coincide. Set \(N=XY^\top\). Then \(\langle N,P_i\rangle\ge R-2a_i\), since the contraction \(X^\top P_iY\) fixes the kernel of \(X-P_iY\) of dimension \(R-a_i\). The centered permutations have Gram matrix \(39I-\mathbf1\mathbf1^\top\). Cauchy–Schwarz on their sum and projection onto their span using the inverse Gram matrix give, for \(T=9R-2S>0\),
\[
 T^2\le270R,\qquad
 T^2\le30\left(39R-\sum_i(R-2a_i)_+^2\right).
\]
When an individual lower bound is negative simply discard that squared term. Positivity of \(T\) is checked across the full numerical range.
