# Fixed directions and proof scope

## One simultaneous open set

We have excluded every possible nonempty component at the independent slopes. This proves separation through 39 there. To pass from this statement to fixed lists, take any size \(1\le b\le39\) and any nine permutations of its labels. Write the equations
\[
 x_j^+-x^-_{\sigma_i(j)}+z_i(y_j^+-y^-_{\sigma_i(j)})=0.
\]
At independent slopes the real kernel lies in the union of the finitely many subspaces imposing one opposite coincidence. One of them contains the entire kernel because a finite union of proper linear subspaces cannot cover a real vector space. The forced pair may depend on both \(b\) and the tuple. For this permutation tuple append the corresponding two coincidence equations. If the original rank is \(h\), the augmented minors of order \(h+1\) vanish identically by independence, while some original minor of order \(h\) is a nonzero polynomial. Preserving that minor preserves the coincidence. For rank zero take the empty minor to be one. Multiply one such minor for each tuple and size. Every evaluation away from the zero set rules out a nonempty disjoint-support pair after cancellation. Substituting row ratios and clearing denominators, including the first entries of all rows as factors, gives the asserted nonempty open set in matrix space.

## An explicit list

The open set just constructed can exclude vertical rows by design. Use a separate argument on the chart normalizing the first three projective rows to \((1,0),(0,1),(1,1)\), by an invertible change of coordinates and row scales. The six other slopes are independent over the field of the first three original slopes, since the fractional-linear transformation is invertible there. Eliminate the negative coordinates using the first two matchings. The remaining matrix has \(2b\) columns with rows
\[
 \big(e_j-e_{\sigma_1^{-1}\sigma_i(j)},\
 t_i(e_j-e_{\sigma_2^{-1}\sigma_i(j)})\big)
\]
for \(3\le i\le9\), where \(t_3=1\) and \(t_{4+j}=u_j\) for \(0\le j\le5\). Each tuple in this chart has the corresponding coincidence inclusion since invertible coordinate changes and individual row scales preserve the equations and coincidences. The pair argument applies again with constant coincidence equations after elimination.

Translations give two kernel dimensions. Each matching's rows sum to zero. Hence every nonzero original minor has order at most \(2b-2\le76\) and degree at most \(b-1\le38\) in each variable separately. On the complex unit torus each row has norm at most two, so each coefficient is bounded in absolute value by \(2^{76}\) by Hadamard's inequality and Fourier averaging. Distinct monomials have distinct exponents in base \(B=2^{77}\) upon setting \(u_j=B^{39^j}\), by uniqueness of base-39 digits. Divide by the least occurring power of \(B\). Reduction modulo \(B\) leaves its lowest nonzero integer coefficient, whose magnitude is less than \(B\). The estimate is on each minor separately, with no degree bound needed on their product. Thus all needed minors survive simultaneously. This is the mass-39 version of D37 §9.3. No expansion of the powers, whose largest exponent of two is 6,947,263,323, is required. Keeping the previous radix 38 would fail the digit-injectivity argument because \(u_0^{38}\) and \(u_1\) would evaluate identically. This observation alone says nothing about whether the old list works at 39.

**An actual minor at the digit boundary.** Take the first two matchings equal to the identity and the next three equal to the same 39-cycle on labels \(0,\ldots,38\). Retain the first 38 differences in the cycle for slope \(u_0\), the first 37 for slope one and difference number 38 for slope \(u_1\). Delete the last site in each coordinate. Pair rows and columns by the starting site of a difference, putting the \(u_0\) row second. The 76-square matrix is block upper triangular with determinant
\[
 (u_0-1)^{37}(u_0-u_1).
\]
The two monomials just mentioned both occur in this one minor. Radix 38 combines them, although it need not kill the polynomial. The example concerns the complete permutation family in the transfer proof. The repeated matchings themselves force coincidences.

The empty input is immediate, and different total sizes have different output lengths. For the lower bound, D37 Theorem 2 gives a collision for every eight-row list at 30. Add the same nine points on both sides. Equality of their reports persists, and their signed difference stays nonzero. Any shorter list extends to eight. This proves the minimum assertion for 39.

## Sources and verification status

Kotaro Tanzawa set the research question and the 39-point scope, directed the work, specified verification priorities and requested revisions. He takes responsibility for the claims and any errors. OpenAI ChatGPT and Codex contributed substantially to proof development, case analysis, attempts at refutation, programming, computations, drafting, editing and typesetting.

The author makes no claim to have personally checked every line of the proofs, code, computations or sources. This preprint is unrefereed. No complete independent certification, end-to-end formal verification or priority claim is made.

The following works supplied arguments, tables, text, software and typesetting adapted here.

* K. Tanzawa, *Nine fixed directions separate planar multisets through 38 points*, D38 Rev01, [DOI 10.5281/zenodo.25857031](https://doi.org/10.5281/zenodo.25857031), in particular the independent-slope theorem, enumeration, stress, line and moment proofs and the fixed-list argument.
* K. Tanzawa, *Nine fixed directions for planar multisets*, D37 Rev01, [DOI 10.5281/zenodo.25847622](https://doi.org/10.5281/zenodo.25847622), especially the reduction, small cases, determinant bounds, moment pencils and eight-row obstruction. Its complete release is nested in D38.

Kotaro Tanzawa licenses the original text, tables and data under CC BY 4.0 and the original software under the MIT License, to the extent he holds the relevant rights. Earlier works, third-party material and fonts retain their own terms. See RIGHTS.md in the accompanying archive. Changes include the endpoint, proofs, census and checkers. The finite computations check the enumeration, partition into cases and specified finite hypotheses. The geometric and algebraic implications, including specialization, are ordinary arguments. The through-38 induction uses the single corrected S4 step in Section 15.

\clearpage

## The correction and the additional arguments

For H1 see K. Tanzawa, *Corrigendum to the mass-34 argument for nine fixed directions*, v1.0, pp. 2–3, [DOI 10.5281/zenodo.25860138](https://doi.org/10.5281/zenodo.25860138), [fixed source 0152fb12](https://github.com/jojokiti-boop/anonymous-projection-research/tree/0152fb12ddeac7b736f135646bade5ce333bac7f/corrections/nine-directions-d37-d38-s4/v1.0), 1 January 2027. Page 3 replaces the two affected paragraphs. The order-free check H2 is supplementary.

AI assistance included the field and rank analysis, the third Vandermonde relation, the triangle count, the two-hyperplane argument and the eight relations in Section 10, as well as the mass-nine array and four-value determinant in Section 11. The exact load, residue estimate, missing maps and stress exclusion of the upstream case are D39 arguments. A3 is supplementary.

## Reading the dependencies

Each decision has the key (raw index, reading number) in the ledger. The following links distinguish a common hypothesis from a case split and an alternative argument. The counts on these lines overlap.

* **Every decision.** Read \hyperref[h0.-quantifiers-and-order-of-use]{H0} before Section 2. The upstream implication uses \hyperref[h1.-the-replacement-for-both-paragraphs-of-s4]{H1}. The mass-34 repair is used once in the proof through 38. It supplies no new exit at mass 39.
* **The four-edge case.** \hyperref[d1.-fields-filtration-and-the-saturated-determinant]{D1}, D2 and the row bound of D3 are used on all 60 raw rows, one reading each. I12 stops there on 232–235. F12 on 175–201 and 203–231 also uses the isotropy corollary of D3 and \hyperref[d4.-fifth-tensor]{D4}. Rows 174 and 202 take C-short.
* **Load.** All 56 F12 readings use \hyperref[l1.-coefficients-and-eight-relations]{L1} for the coefficient space and the injection. \hyperref[l2.-when-the-eight-relations-exhaust-the-kernel]{L2} uses maximality for equality. That equality is invoked only in the rank-four residual case in R2.
* **Constants.** \hyperref[r1.-residue-rank-and-constant-normals]{R1} uses the row theorem of D3. The bound is on the number of constant generators, not on the dimension of the full polynomial coefficient span. R2 uses that bound and the load estimate to finish D4.
* **Layers.** The full conclusion of Lemma F serves 235 readings (124 F10, 55 F11 and 56 F12). Its first proof covers every subcase. With four noncollinear values it treats a last slice of mass three by summing rectangles in cosets, even when that slice has zero mixed quadratic. Hence A3 in the \hyperref[a-second-proof-for-a-noncollinear-exceptional-layer]{second proof} carries no required exit. A1–A2 likewise offer an alternative for three noncollinear values. The collinear case with zero exceptional quartic stays in the first proof.
* **Physical dimension three.** \hyperref[t3.-three-coordinates-in-place-of-the-triangle-argument]{T3} gives a second proof for the affected pair at mass 34. At 39 its sum bound with the equality condition detects 315 readings. The full three-coordinate comparison detects 1,419, of which 1,376 are assigned to K-three. The other 43 retain their exits.

The F12 steps concern a single lift. In particular the constant space used to test the residual matrix comes from the full normal module at its base nodes.
