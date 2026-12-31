# From independent slopes to fixed lists

## One open set for the full observation matrices

Sections 1–8 rule out a nonempty cancelled collision for any nine algebraically independent real slopes. To see what is uniform in this assertion, fix \(1\le b\le37\) and a tuple of nine permutations \(\sigma_i\) of the \(b\) negative labels matched to the positive labels. Use all \(4b\) real input coordinates as variables. The rows of \(H(z)\) express
\[
 x_j^+-x^-_{\sigma_i(j)}+z_i(y_j^+-y^-_{\sigma_i(j)})=0
 \qquad(1\le i\le9,\ 1\le j\le b).
\]
At independent slopes the kernel consists of pairs with identical multisets. In particular it is covered by the \(b^2\) subspaces imposing one equal opposite pair. Over the reals one such subspace contains the kernel. Indeed a finite union of proper subspaces cannot cover a vector space, by taking the product of nonzero linear forms vanishing on the respective subspaces. Denote the two equations of that pair by \(J\).

Let \(d\) be the rank of \(H\) there. One \(d\)-minor is nonzero, taking the empty minor as one. All \((d+1)\)-minors of the matrix with \(J\) appended vanish identically as polynomials over the integers by algebraic independence. Consequently whenever the chosen minor survives, the same kernel inclusion holds. The choice of pair and minor can depend on the permutation tuple and on \(b\). Multiply the chosen nonzero minors over these finitely many possibilities. At any nonzero evaluation a cancelled nonempty pair of multisets cannot have the same reports, since its matchings would force an opposite coincidence.

Substitute \(z_i=D_{i2}/D_{i1}\), clear denominators and include all \(D_{i1}\) as factors. The resulting polynomial is nonzero by setting all \(D_{i1}=1\). Independent row rescaling leaves equality of reports invariant. This proves the full real matrix assertion. A nonzero polynomial has an integer nonzero evaluation by induction on the variables, retaining a nonzero coefficient at each step. This already proves integer existence.

## The quantifier behind specialization

The proof does not require one pair common to different matching patterns. The pair is fixed over the entire kernel of a single pattern at its generic rank. At exceptional parameters that rank might drop. Merely giving different row slopes need not preserve it. For an explicit choice it suffices to protect the minors individually. The coefficient size of their product will play no role.

The polynomial in Section 9.1 includes the first entry of every row as a factor. It necessarily vanishes on the list in Section 9.3, whose second row is \((0,1)\). To justify that list we change coordinates at independent slopes and apply the kernel argument again on the normalized chart. This proves separation there without assuming membership in the particular open set constructed in Section 9.1.

\clearpage

## An explicit power representation

The next ordinary lemma gives a single substitution that preserves every required nonzero minor for every matching tuple. Compare the eight-row specializations in [T29, Section 18].

**Lemma.** The following nine primitive integer observation rows work simultaneously through size 37.
\[
 (1,0),\quad (0,1),\quad (1,1),\qquad
 (1,2^{\,73\cdot37^j})\quad(0\le j\le5).
\]
Only the powers are specified. The largest exponent is \(5\,062\,108\,861\). Computational efficiency of this list is not asserted.

**Proof.** Begin at algebraically independent slopes. A common invertible change of coordinates and individual nonzero row multipliers give the first three rows in the order displayed. For instance express the third as a combination of the first two, with both coefficients nonzero, and use those scaled first two as a basis. On the projective line this is an invertible fractional linear map defined over the field of the first three slopes. The other six slopes \(u_0,\ldots,u_5\) in the new basis are finite and algebraically independent over that field, since each original slope can be recovered rationally. An invertible coordinate change gives a bijection on input multisets, so the normalized list still separates.

For the fixed matchings, the first two observations identify \(x^-_h=x^+_{\sigma_1^{-1}(h)}\) and \(y^-_h=y^+_{\sigma_2^{-1}(h)}\) separately. Substitute them exactly. The remaining \(7b\) equations form a matrix \(H'\) in \(2b\) positive coordinates, with rows
\[
 \big(e_j-e_{\sigma_1^{-1}\sigma_i(j)},\quad
        t_i(e_j-e_{\sigma_2^{-1}\sigma_i(j)})\big),
 \quad t_3=1,\quad t_{4+j'}=u_{j'}\ (0\le j'\le5),
\]
where \(e_j\) denotes a coordinate row. The eliminated variables are recovered uniquely at every parameter value. The finite-union argument at the six independent parameters supplies a pair of coincidence equations in these reduced variables. For fixed matchings these equations have constant integer coefficients. All stacked minors of order greater than the generic rank of \(H'\) vanish identically. Thus only nonzero minors of \(H'\) itself need protection.

Two common translations are in its kernel, so each nonzero minor has order \(D\le2b-2\le72\). Within each observation the \(b\) rows sum to zero. A nonzero minor therefore uses at most \(b-1\le36\) rows of that observation, bounding the degree in its variable by 36. Each determinant has integer coefficients. On the complex unit torus every row has Euclidean norm at most two, also after column restriction. Hadamard's inequality bounds its determinant by \(2^D\). Each coefficient is bounded by the same number, since it is the average of the determinant times the conjugate monomial over that torus. Equivalently average over the 37th roots of unity in each variable, using the degree bound.

Set \(B=2^{73}\) and \(u_j=B^{37^j}\). Different monomials have different exponents of \(B\) by uniqueness of the six base-37 digits. In a nonzero determinant divide the substituted sum by the lowest occurring power of \(B\). The resulting integer is congruent modulo \(B\) to its nonzero lowest coefficient of absolute value at most \(2^{72}<B\). It cannot vanish. This works simultaneously for every size and matching tuple, even though we have not enumerated them. For each tuple the original rank is retained, and the identically vanishing stacked minors prevent any rank increase on adjoining the selected pair. A nonempty cancelled collision would therefore contain equal opposite sites. This contradiction proves the assertion. \(\square\)

This construction depends on the independent-slope separation theorem. The exact small examples in the archive check the substitution algebra only. The proof does not rely on expanding the indicated integers.
