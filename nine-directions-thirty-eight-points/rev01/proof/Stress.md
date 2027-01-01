# Stress loads, sorted capacities and the mass-38 audit

This note uses the algebraic coefficient spaces and the maximal lift for **one** connected matched configuration of mass 38. It invokes the mass-independent portions of D37 Rev01 §§1,3,4,6,7. No parity assertion at 37 enters. At rank three the six-, seven- and eight-pencil cutoffs are 40, 42 and 42. Thus each physical pencil uses at most five rows. The tests here do not require the separate exclusion of two five-row pencils.

## Domain and fourth-moment exits

The script covers all \(r=3,R\ge10\) and \(r=2,R=12,13\) indices. The ordinary rank-two and rank-three first-order bound gives codimension at most \(R-1-(9-r)\). At bound at most four use D37 §4, and at bound five use the accompanying extension. This proves fourth and lower moment equality. With \(T=9R-2S,c=T/261,E=R-Tc\), D37 §3 then requires
\[
 U=(R-29c)(R+9c)/38-E\le c\sqrt{38E}.
\]
Both signs \(U>0, U^2-38Ec^2>0\) are checked exactly at \((10,20),(11,23),(12,27),(13,30)\) when the codimension bound permits this exit. For comparisons with 37, test the Gram condition \(E\ge0\) first. At \(n=37,\ (R,S)=(11,23)\) it already fails with \(E=-37/252\). No real square root or scalar exclusion is used there. At 38 every retained row has \(E\ge0\). The entries labelled `fifth` are referrals to the separate mass-38 geometric proof of \((10,21)\).

The fourteen rank-two indices still requiring treatment here all have seven singleton bits, one triangle, zero bit slack and no higher faces. Thus seven distinct active slopes account for the singletons, the ordinary second and third products are square-free and the contraction equations of D37 §3 apply. A scalar cubic needs seven active labels by its six-label contraction calculation. A prioritized triangle through such a label costs four incidences there. Thirteen indices have fewer than seven ranks at least four. The last index has \(e>3\) and at most one rank greater than four, exactly the hypotheses of the rank-four bipartite argument of D37 §3. Its three parts give \(e\le3\), a contradiction. No assumption that the 37-point table exhausts these alternatives at mass 38 was used.

## Rank-three stress test

For a selected \(d=S-2R+1\) dimensional subspace of stresses, let \(L\) be its image under
\[
 F(v)_{ij}=(\partial_j B)(v_i),\qquad \ell=\dim L,\quad K=\ker F,\quad k=d-\ell.
\]
All calls have \(d>0\). Use D37 §3's skew map, including the generic-center conic computation. Thus \(L\subseteq\bigwedge^2 Z\), with \(\dim Z=4\). Use the following enlarged definition of the local ranks, allowing **all** parameter derivatives including auxiliary ones:
\[
 \rho_i=\operatorname{rank}\big[w\in W_i\longmapsto ((\partial B)(w))_{\partial}\big]\le a_i-1,\qquad W_i=\ker(B|_{A_i}).
\]
The coordinate contraction rank of \(L\) is bounded above by \(\rho_i\), since even its slope coordinates alone suffice for that contraction. Every auxiliary derivative annihilates every stress component in this pairing. Indeed differentiating the node identities twice, first by the auxiliary derivative then by slope \(i\), and summing over the components of a fixed stress, gives \((\partial_{\mathrm{aux}}B)(v_i)=0\). The other terms cancel by the two stress equations. Thus the component of \(K\) at \(i\) still has dimension at most \(\sigma_i=a_i-1-\rho_i\). No vanishing on all of \(W_i\) is presumed. If \(a_i\ge2\), then \(\rho_i\ge1\), since otherwise the ratio of the two nonzero values of \(B\) on two independent algebraic basis vectors would have all derivatives zero. This ratio would be algebraic and contradict injectivity. In particular a kernel stress vanishes at every block of rank one or two.

The skew restrictions are D37 §3 with one relaxation. For \(\ell=4\), require only one coordinate of rank at least three. Indeed the two-dimensional annihilator pencil either has only decomposable members, with supports in a fixed three-space containing at most five coordinates, or contains at most two decomposable projective members, with support planes covering at most eight coordinates. Every coordinate of rank at most two must belong to those supports. This relaxation removes the need for any two-pencil exclusion. The stronger implications when a coordinate has rank one, and all other dimensions' constraints in `skew`, follow from the corresponding exterior algebra arguments there. We omit the separate \((10,21)\) pencil test entirely.

## Restoring derivative orders and the auxiliary branch

Use the sorted active slope caps \(a_1,a_2,a_3,a_5,a_6,a_7\) in the original greedy order from D37 §3. Remove every auxiliary bit at the cost of its frequency from the bit slack, since none of its occurrences can be charged. Merge every higher bit of an actual slope into its low bit by adding the frequencies. That low bit has at least as many occurrences initially, since replacement of the high bit by the low one is injective for faces lacking the low bit, while joint faces contribute equally to both counts. This remains valid if the low bit has already acquired other frequencies. A merger cannot reduce the upper bound needed on the actual distinct charges, since joint incidences are counted twice in the sum. The final positive excess of the six sorted frequencies over the six sorted caps must fit the remaining slack by the exchange argument. The recursion `merges` permits every such operation, including superfluous assignments which may not arise geometrically. It finds no valid history of length greater than one in the rows where it is invoked.

Write \(e_0,f_0,t_0,b_0\) for the binary pair, triangle and four-face counts and slack. In a feasible length-one history there are only three options.

* A single auxiliary bit of frequency one costs the full slack one. Only its singleton occurs. The ordinary counts remain \(e=e_0,f=f_0,t=t_0\).
* A single higher bit of frequency one gives a square. Thus \(e=e_0+1,f=f_0,t=t_0\).
* A single higher bit of frequency two occurs only at binary slack zero. It cannot have a joint occurrence with its low bit. The extra singleton is a square and its one incident edge is a repeated mixed cubic, giving \(e=e_0,f=f_0+1,t=t_0\).

Higher exponents beyond the second bit would require further singleton bits. When no merger is needed all six bits are distinct slopes. All stress invocations have no five-face. The script computes
\[
 B_* = 6+2e+3f+4t-(S-R).
\]
This subtracts one from the binary slack for the lone auxiliary case. To see why, reorder derivatives with auxiliaries first and a maximum-weight physical basis omitted for weights \(\rho_i\), as in D37 §3. Total ordinary degree increments are invariant. Even with an extra auxiliary first derivative, only six slope labels survive in order one modulo the auxiliary and original span. At omitted nodes all selected columns vanish upon restriction by downward closure. At any other node, differentiation of \(P(z_i)|_{A_i}=0\) makes the rank of the restrictions through order two at most \(1+\rho_i\), including mixed auxiliary-slope derivatives in the enlarged map above. Each higher column contributes at most its ordinary order in total over all nodes. The determinant thus requires
\[
  2e-B_*=S-R-6-3f-4t\le\sum_{\mathrm{active}}\rho_i
   \le \rho_{(1)}+\rho_{(2)}+\rho_{(3)}+\rho_{(5)}+\rho_{(6)}+\rho_{(7)}.
\]
The same active sum is at most two thirds of the total by the prefix rank bound. Crucially, no auxiliary singleton supplies a seventh unit of order-one credit. Neither does the argument require it to remain isolated in every priority order.

## Kernel load and restoration of the paired labels

**Kernel load lemma.** For \(k>0\), let \(C_i\subseteq W_i\) be the component images of \(K\), and put \(c=\sum_i\dim C_i\le\sum_i\sigma_i\). Then \(u=c-k-1\) is positive, \(c\ge5\), and
\[
 c\le L(u),\qquad c\le 7\text{ if }u=4,
 \qquad L(u)=u+\sum_{j=0}^{u-1}\operatorname{popcount}(j).
\]
Indeed, on \(\bigoplus_i C_i\) consider the unweighted sum map \(s((w_i)_i)=\sum_i w_i\), and write \(Z_0=\operatorname{diag}(z_i)\). For \(v\in K\) the two defining stress equations are \(s(v)=s(Z_0v)=0\). Both \(K\) and \(Z_0K\) therefore lie in the kernel of this one unweighted sum map. We do not require the elements of \(Z_0K\) to be stresses. The space \(Z_0K\) is not contained in \(K\), since otherwise interpolation in the diagonal map would give a nonzero stress on a single block. Their sum has dimension at least \(k+1\). Hence \(\dim\sum_i C_i\le u\). This span has load at least \(c\) and hits at least five matching spaces by stress support. The real-subspace load bound and the strict four-space observation apply. This proves the lemma even when the component images occupy only a proper subspace of the common derivative kernels. In particular \((k,\sum\sigma_i)=(2,5),(3,8),(4,9)\) are impossible.

The independent coordinate-basis bound of D37 §3 is still
\[
 k\le \sigma_{(1)}+\sigma_{(2)}+\sigma_{(5)}+\sigma_{(6)}.
\]
First apply its suffix-cost relaxation \(\sum \sigma_i\ge\mathrm{cost}(k)\) and the kernel load lemma. Enumerate sorted \(\rho\), using only the necessary order-statistic bounds. Finally restore every possible pairing of this sorted list with the actual ranks, recompute \(\sigma_i\) and sort those values anew. This last test is needed on just one branch, index 898 numbered from zero. Its rank word is \(124444444\), \(k=4\), and the three relaxed \(\rho\) lists are \(011111222,011111223,011112222\). The line and the plane both have zero \(\sigma\). At least three of the other labels have \(\rho_i\ge2\), so \(\sigma_{(5)}\le1\) and \(\sigma_{(6)}\le2\). This gives \(k\le3\), excluding the branch.

## A second enumeration keeping the label pairs

We verified the same 809 rank-three indices in a different order in `paired.py`. First partition the bits into six nonempty unlabeled slope groups and one possibly empty unused group. Sum the frequencies in each of the six groups, order them, cap them as before, and ask for total credit at least \(S-R\). The unused group gets no credit. This includes every possible assignment of auxiliaries and slope bits. There are 127 empty searches and 692 readings on the remaining 682 indices. Deduplicating only identical rank lists, coefficient dimensions and ordinary readings leaves 413 inputs.

For each such input enumerate the actual pairs \((a_i,\rho_i)\), with \(\rho_i=0\) on a line and \(1\le\rho_i<a_i\) elsewhere. Use symmetry only between equal \(a_i\)'s. This gives 2,118,049 vectors over all inputs, with 455,576 passing the active-sum bound. For each allowed skew dimension apply the skew test, the kernel load lemma and, if \(k>0\), require five positive \(\sigma_i\)'s. Without using the suffix-cost recursion or a separate total-weight bound, this leaves 147 choices of vector and skew dimension, including three at index 898. Directly testing the four-coordinate bound rejects every one. Both computations use the same mathematical inequalities.

## Replay

Run `python3 -B check.py INPUT OUTPUT_DIR` with the sorted 1,441-row JSON array or a dictionary containing it under `rows`. The compact array digest is checked before use. The first CSV gives one rule per covered raw index. The second keeps the 1,026 branches of these 1,016 raw indices, distinguishing each viable ordinary profile after the frequency tests. The integer in the last column counts sorted rank lists rejected at the label-restoration stage. The run includes deletion and same-length substitution controls, weakened versus full kernel and pairing checks, opposite scalar signs and the six rank-five inequalities. Fifty-six indices point to the separate fifth-moment analysis. These are arithmetic replay checks of the stated ordinary proof. They do not formalize the geometric implications.
