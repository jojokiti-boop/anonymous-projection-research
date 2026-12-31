# Nine fixed directions for planar multisets

~~~{=latex}
{\large\bfseries\color{navy}Kotaro Tanzawa}\quad {\small Independent Researcher, Japan}
~~~

**Abstract.** Nine directions chosen in advance suffice to identify every multiset of at most 37 points in the real plane from its unpaired projections. We give explicit integer directions. For every list of eight directions there is an ambiguity at size 30. Thus the minimum is nine throughout the interval from 30 to 37. The upper proof combines a finite enumeration of necessary rank conditions with moment identities and decompositions into layers for a single system of matchings.

## Statements and order of quantifiers

For a list \(D\) of \(m\) real rows of length two, define
\[
 \mathcal P_D(X)=\big(\{\!\{D_i x:x\in X\}\!\}\big)_{i=1}^{m}.
\]
Here \(X\) is an unordered list of \(n\) points of \(\mathbb R^2\) counted with multiplicity. The observation has no correspondence across rows. Equivalently form a point matrix and sort each column of \(XD^\top\) separately. Say that \(D\) separates size \(n\) if equality of reports implies equality of the two multisets for all pairs of size \(n\). Let \(m_2(n)\) be the least length for which such a list exists.

**Theorem 1.** A nonempty Zariski open subset of \(\mathbb R^{9\times 2}\) consists of lists separating every size \(1\le n\le37\) simultaneously. In particular there is one list independent of both inputs and of \(n\) in this range. Section 9.3 also specifies a list of nine primitive integer rows with this property.

**Theorem 2.** For each real eight-row list there exist two different size-30 multisets with the same report. For each real nine-row list there exist two different size-59 multisets with the same report. The inputs may depend on the list. Repetitions and zero rows are allowed in the lists.

**Corollary.** The exact values and the separate obstruction are
\[
     m_2(n)=9\quad(30\le n\le37),\qquad m_2(n)\ge10\quad(n\ge59).
\]
Common padding preserves failure. Any shorter list may be extended to the stated length and its extra reports discarded. The equality uses only separation through 37 and failure of every eight-row list at 30. No eight-row upper bound at 29 enters. The range 38 through 58 is undecided here.

## Reduction to a single labelled realization

Fix nine real slopes \(z_i\) algebraically independent over the rationals, with rows \((1,z_i)\). They are still independent over the real algebraic numbers \(F\). Cancel equal occurrences of opposite sign. In every row choose a bijection of the remaining positive occurrences to the negative occurrences with the same value. At a tie choose any such bijection. Each connected component of the resulting graph is closed under all nine matchings and balanced. Any nonempty component has mass \(b\ge9\) per sign, since an edge repeated in two independent rows would have equal endpoints, impossible after cancellation.

Use Section 2 before imposing any parity test at 37. A nonempty component in a counterexample through 37 would have \(b=37\). It consumes the entire input on both sides. Neither a second component nor a previously cancelled copy can be present.

Fix the labelled pattern of this component. A physical lift assigns points in \(\mathbb R^r\) so that all matched differences in row \(i\) are nonzero multiples of one vector \(d_i\), the \(d_i\) span, and projection to a plane gives an admissible realization at independent slopes with opposite supports disjoint. Require a projection separating distinct lifted sites. One exists in dimension two, and \(r\le9\). Maximize \(r\) over all such realizations of the pattern. Same-sign coincidences may split. Fix one maximizing lift. Its sites and the nine labelled matchings are used together for all subsequent tests. The planar image of \(d_i\) is in the kernel of the corresponding observation row.

\clearpage

## Reading the proof

The six bound appendices contain the earlier planar arguments. P, E, S, N, P7 with a decimal, and VII label these appendices. Section 2 gives the transition through 36. Section 3 constructs necessary conditions at 37. It uses the independent two-pencil lemma at the end of Section 6. Section 4 proves the fourth-moment input. Section 5 lists every surviving rank tag. Sections 6–8 exclude them geometrically. Section 9 passes to fixed real and integer rows. Section 10 proves Theorem 2 separately. Section 11 gives comparisons, credits and the scope of verification.

The argument is ordinary mathematics with finite certificates. A survivor in a table certifies no geometric realization. The nine-row claims have no end-to-end formal verification.

## Notation and conventions

\begin{center}\small
\renewcommand{\arraystretch}{1.25}
\begin{tabular}{ll}
\toprule
Symbol & Meaning in the reduction\\
\midrule
\(b,n\)& actual mass per sign and allowed size, equal at the last step\\
\(r\)& maximal physical dimension for the fixed matching pattern\\
\(F,V,R\)& real algebraic numbers, coefficient space, its dimension over \(F\)\\
\(A_i,a_i,S\)& span of row-\(i\) matching differences, its dimension, sum of dimensions\\
\(M,W,W_i\)& map to the physical lift, extended kernel, \(W\cap A_i\)\\
\(\Lambda\)& relations in the sum of the \(W_i\)\\
\(P(t)\)& moving observation covector, \(P(z_i)|_{A_i}=0\)\\
\(F_0(u)\)& total number of binary ones among \(0,\ldots,u-1\)\\
\bottomrule
\end{tabular}
\end{center}

Except where explicitly qualified as physical, a line or a plane in a rank word means a matching space of dimension one or two in the coefficient space. A physical pencil is a set of direction lines in a common two-dimensional physical subspace. The load on a subspace is the sum of its intersection dimensions with all nine matching spaces. Scalar extension of \(V\) preserves all ranks of matrices over \(F\). It can introduce a kernel for the physical map \(M\).

For coordinates \(x_j^+,x_j^-\) in the coefficient space the signed moment of order \(h\) is
\[
 T^{(h)}=\sum_{j=1}^b (x_j^+)^{\otimes h}-\sum_{j=1}^b(x_j^-)^{\otimes h}.
\]
It acts on \(h\) covectors. Its diagonal determines the full tensor by polarization. The matching in row \(i\) implies equality of the signed lists after passage to \(V/A_i\), so all these tensors vanish after this quotient in every slot. Vanishing through degree \(h\) on the original space is equivalent to agreement of the two sums on every polynomial of degree at most \(h\). In particular one may multiply a test by a selector of degree \(j\) to isolate a layer and retain degree \(h-j\) there.

## Proof index

\begin{center}\small
\begin{tabular}{llr}
\toprule
Sections & Subject & Start page\\ \midrule
2 & Mass through 36 & \pageref{Through36-the-mass-boundary-and-the-earlier-planar-proofs}\\
3--4 & Reduction and fourth moment & \pageref{reduction-plane-reduction-at-mass-37}\\
5 & Complete index of residual tags & \pageref{Cover-from-533-arithmetic-rows-to-five-geometric-arguments}\\
6--8 & Ordinary geometric exclusions & \pageref{Low-the-low-coefficient-dimensions-at-mass-37}\\
9 & Specialization and integer directions & \pageref{Transfer-from-independent-slopes-to-fixed-lists}\\
10 & Universal obstructions & \pageref{Lower-obstructions-for-every-eight-row-and-nine-row-list}\\
11 & Limits and references & \pageref{Notes-scope-prior-work-and-verification}\\
\bottomrule
\end{tabular}
\end{center}
