# Fixed directions, comparison and limits

## One simultaneous open set

We have excluded every possible nonempty component at the independent slopes. This proves separation through 38 there. To pass from this statement to fixed lists, take any size \(b\le38\) and any nine permutations of its labels. Write the equations
\[
 x_j^+-x^-_{\sigma_i(j)}+z_i(y_j^+-y^-_{\sigma_i(j)})=0.
\]
At independent slopes the real kernel lies in the union of the finitely many subspaces imposing one opposite coincidence. One of them contains the entire kernel because a finite union of proper linear subspaces cannot cover a real vector space. For this permutation tuple append the corresponding two coincidence equations. If the original rank is \(h\), the augmented minors of order \(h+1\) vanish identically by independence, while some original minor of order \(h\) is a nonzero polynomial. Preserving that minor preserves the coincidence. Multiply one such minor for each tuple and size. Every evaluation away from the zero set rules out a nonempty disjoint-support pair after cancellation. Substituting row ratios and clearing denominators, including the first entries of all rows as factors, gives the asserted nonempty open set in matrix space.

## An explicit list

The open set just constructed can exclude vertical rows by design. Use a separate argument on the chart normalizing the first three projective rows to \((1,0),(0,1),(1,1)\), by an invertible change of coordinates and row scales. The six other slopes are independent over the field of the first three original slopes, since the fractional-linear transformation is invertible there. Eliminate the negative coordinates using the first two matchings. The remaining matrix has \(2b\) columns with rows
\[
 \big(e_j-e_{\sigma_1^{-1}\sigma_i(j)},\
 t_i(e_j-e_{\sigma_2^{-1}\sigma_i(j)})\big)
\]
for \(3\le i\le9\), where \(t_3=1\) and \(t_{4+j}=u_j\) for \(0\le j\le5\). The pair argument applies again with constant coincidence equations after elimination.

Translations give two kernel dimensions. Each matching's rows sum to zero. Hence every nonzero original minor has order at most \(2b-2\le74\) and degree at most \(b-1\le37\) in each variable separately. On the complex unit torus each row has norm at most two, so each coefficient is bounded in absolute value by \(2^{74}\) by Hadamard's inequality and Fourier averaging. Distinct monomials have distinct exponents in base \(B=2^{75}\) upon setting \(u_j=B^{38^j}\), by uniqueness of base-38 digits. Divide by the least occurring power of \(B\). Reduction modulo \(B\) leaves its lowest nonzero integer coefficient, whose magnitude is less than \(B\). Thus all needed minors survive simultaneously. This is the mass-38 version of D37 §9.3. No expansion of the powers, whose largest exponent of two is 5,942,637,600, is required. Keeping the previous base 37 would fail the digit-injectivity argument because \(u_0^{37}\) and \(u_1\) would evaluate identically. This observation alone says nothing about whether the old list works at 38.

D37 Theorem 2 supplies, separately, the failure of every eight-row list at 30 and every nine-row list at 59. Common padding preserves failure and shorter lists can be extended. This proves the equality and interval in the opening statement. The proof uses real multisets with integral multiplicities. It does not give a signed-weight analogue for arbitrary real masses.

## Comparison of results and hypotheses

The reference edition is K. Tanzawa, *Nine fixed directions for planar multisets*, Rev01, [DOI 10.5281/zenodo.25847622](https://doi.org/10.5281/zenodo.25847622), Theorems 1–2 and §§1–10. That paper supplies separation through 37, the algebraic framework, the specialization method and both universal obstructions used here. The new step is the even mass 38. All citations to D37 refer to the unchanged copy in this package.

**Real multisets.** C. G. Lester and R. H. Sørensen, [arXiv:2611.06470v4](https://arxiv.org/abs/2611.06470v4), Theorem 1.3, combine collisions by products. In the plane, every list of eight directions fails by size \(6\cdot12/2=36\), and every list of nine by \(10\cdot12/2=60\). Their Remark 3.4 records computational separation of eleven points by six generic directions and fourteen by seven, using Latin rectangles and matching graphs. Both the five-direction grouping and the remark appear by v2. Theorem 1.4 gives a generic dichotomy at each fixed triple of dimension, row count and input size. It leaves the choice of side to be established. We exclude each possible nonempty component and preserve a kernel inclusion for each pattern.

N. Dym, M. Wellershoff, E. Tsoukanis, D. Levy and R. Balan, [arXiv:2510.22186v3](https://arxiv.org/abs/2510.22186v3), Theorem 4, give the full-spark sufficient count \(n(k-1)+1\), hence 39 at \(k=2,n=38\).

**Weighted and lattice variants.** A. Koide, [Figshare 35149954 v1](https://doi.org/10.6084/m9.figshare.35149954.v1), Theorem 1.1, proves that almost every six-direction list separates all positive planar measures on at most eleven sites, with arbitrary masses. Every six-direction list fails at twelve sites per side or fewer. The proof uses singleton fibres, extremal masses and exact incidence tests. In [Figshare 34767996 v2](https://doi.org/10.6084/m9.figshare.34767996.v2), Theorems 2.1, 3.1 and 5.4 use permutation representations and matroid arguments for small supports. The equivalence of multiset and probability-measure injectivity there applies for support bounds two to four. Here the bound is on total integral multiplicity.

D. Sato, [arXiv:2612.31774v1](https://arxiv.org/abs/2612.31774v1), Theorem 1, gives uniqueness through nine for ordinary lattice sets for every seven pairwise nonparallel nonzero integer normals. A particular choice gives a switching pair at ten. The proof uses polynomial interpolation, curves and reduction modulo eleven. The minimum over direction lists in that question differs from failure for every list. Our sites can be arbitrary real points and can repeat.

**Overlap at seven directions.** Q. Zhao, *Seven Views and Fifteen Points*, [DOI 10.5281/zenodo.25847671](https://doi.org/10.5281/zenodo.25847671), Theorem 1.1 and §§2–4, provides distinct ordinary sets of fifteen points for every list of seven nonzero planar rows. There is direct overlap with K. Tanzawa, [Rev12, Theorem 0.1](https://doi.org/10.5281/zenodo.25822571), and the seed in D37 §10. Both exploit the thirty labelled Fano planes, parity classes of size fifteen, complementary slope products, paired completions and a seventh power sum with Vandermonde coefficient of magnitude 105. For distinct directions Zhao also distinguishes the two sets by their maxima in every other direction while matching the first six power sums everywhere. This property concerns the constructed pair. No priority or new construction claim is made here for that overlap.

**General sufficient counts.** Q. Zhao, *Logarithmically Many Sorted Projections in Every Dimension*, [DOI 10.5281/zenodo.25811153](https://doi.org/10.5281/zenodo.25811153), Theorem 2.1 and Corollaries 2.2 and C.2, treats both unrestricted rows and the ordinary moment curve. The proof uses polynomial solution spaces, degree shifts, separation under perturbations and, in Appendix C, complete cancellation. At \(k=2,n=38,d=k-1=1\) the sufficient counts are
\[
 \lceil 2\log_2 76\rceil=13,\qquad
 \max\{2,\lceil 2\log_2 76-1\rceil\}=12
\]
since \(2^{12}<76^2<2^{13}\). The second also works for signed measures with at most \(n\) support sites per side. These upper bounds are compatible with nine at this particular multiset size. For earlier derivative methods see also the source cited in D37, Zhao, [DOI 10.5281/zenodo.25794612](https://doi.org/10.5281/zenodo.25794612).

\clearpage

## Version records

Times are UTC. Zenodo creation times are truncated to seconds. D37 and both Zhao records declare 1 January 2027 as their publication date. The source tables preserve DOI registration times and version links. These events need not coincide with first public access.

| Work | Version or record | UTC | Event |
|:--|:--|:--|:--|
| Lester–Sørensen | v2 | 2026-11-14 10:10:33 | submitted |
| Lester–Sørensen | v4 | 2026-11-24 12:59:25 | submitted |
| Koide, small supports | v2 | 2026-11-14 10:11:26 | published |
| Koide, six projections | v1 | 2026-11-29 03:23:20 | published |
| Sato | v1 | 2026-12-19 00:11:32 | submitted |
| Tanzawa, seven rows | Rev12 | 2026-12-31 05:21:26 | created |
| Tanzawa, nine rows | D37 Rev01 | 2026-12-31 20:35:37 | created |
| Zhao, seven views | 25847671 | 2026-12-31 21:42:20 | created |
| Zhao, logarithmic | 25811153 | 2026-12-31 21:43:08 | created |

The comparison is limited to public statements inspected by 1 January 2027. No equivalent separation theorem was found among those statements. This does not certify novelty or priority.


## What was checked

The unchanged public generator, a separate Python implementation, and a hybrid replay sharing the public arithmetic agree on the ordered 1,441 records. The rank-three stress tests also agree with the paired enumeration in Chapter 7. The E6 displacement computations use exact rationals. The contraction ranks are checked in the field of order 1009 at two lists, and by separate sparse rational elimination at a third list. The agreement and deliberate failures on altered data check the finite tests. Necessity of the enumeration, the load and stress arguments, the moment descents and the passage to fixed directions are ordinary mathematics.

Lean 4.24.0 accepted six arithmetic lemmas. The supplied source prints the axiom dependencies, and its test driver checks two deliberately false variants. The six lemmas cover the two discriminant checks, essential points under numerical inequalities, the six-layer count and mass partitions, and six comparisons against the stated load table. The table itself, the geometric hypotheses, the row generator, full case coverage, the main theorem and the two universal obstructions have no new end-to-end Lean verification here. The underlying D37 archive was checked for integrity and used as a published mathematical dependency. Its full finite replay passed. Its earlier ordinary proofs have not all been rechecked independently.

## Authorship, verification and status

Kotaro Tanzawa specified the problem, directed the work and requested independent attempts at refutation. He specified the scope of these revisions. OpenAI ChatGPT/Codex contributed substantially to the mathematical arguments, case analysis, verification programs, testing, drafting, revision and typesetting. A separate AI-assisted adversarial review examined the arguments and recomputed the finite cases of the preceding draft. It found no fatal gap or counterexample. Human specialist review and an end-to-end formal verification remain outstanding.

Kotaro Tanzawa takes responsibility for this work. This statement does not imply personal verification of every proof step or computation. He licenses the original text, exposition and data under CC BY 4.0 and the original code under MIT, only to the extent that he holds the rights to do so. These grants exclude third-party material and rights of uncertain ownership. The D37 archive and embedded fonts retain their individual terms and notices.
