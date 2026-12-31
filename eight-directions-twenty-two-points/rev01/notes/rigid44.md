# An exclusion at 44 sites without any independence assumption on the directions

This appendix addresses the equality case separately. Its finite checks are in code/rigid44.py using integer polynomials. It is unnecessary for the generic planar theorem, whose differential incidence proof does not depend on the geometric classification below.

**Proposition.** Let eight distinct projective directions in real three-space span that space. Suppose no four lie in a plane through zero and exactly seven triples lie in planes through zero. There is no nonempty finite signed support of at most 44 sites whose sums on lines in all eight directions are zero.

Here sites have nonzero real coefficients after combining coincident terms. No assumption on multiplicity, unit mass, algebraic independence of coordinates, or injectivity of projection to the plane is needed. The hypotheses on the directions in the proposition are essential for the scope of this calculation.

## 1. Consequences of equality

The dual central arrangement has 44 chambers by the formula in the main paper. Each chamber contains a functional with a unique maximizing site. The sets of such maximizers in different chambers are disjoint. Indeed if the same vertex maximized strictly at two such functionals, it would do so all along the segment joining them, contrary to a tied partner where a wall is crossed. Hence there are exactly 44 distinct sites, all exposed vertices, one per chamber. At any functional its maximizing vertices correspond exactly to the chambers incident there. One inclusion follows by continuity, the other by perturbation toward a functional exposing a chosen maximizing vertex. In particular the support is three-dimensional since its differences include all eight directions.

Choose a representative \(v_i\) of each direction. The chamber labels are sign vectors of \((f(v_i))_i\). A wall with sign vector \(w\) having only its \(i\)-entry zero separates two chambers differing at coordinate \(i\). The exposed face at its relative interior consists of their two vertices and the joining segment. A partner in direction \(i\) must be on the same face, so this edge is parallel to \(v_i\). Orient from negative to positive. Its vector is \(\lambda_w v_i\) for some \(\lambda_w>0\), since the positive-side vertex maximizes there. A nonempty sign cell is convex, so this wall label is unambiguous. No three vertices are collinear. Thus the endpoints have opposite coefficient signs. By connectedness of chamber adjacency, the coefficient signs are fixed up to reversal by parity of the number of negative entries.

For every direction a vertex has exactly one line partner, which has opposite coefficient sign. The two chamber labels at these vertices also have opposite entries at that direction, because a functional exposing the first vertex must strictly prefer it to the second, and conversely. This holds for nonedge partners as well.

## 2. Incidence patterns and normal forms

Seven distinct collinear triples of projective points cannot share a pair. The routine coverage enumerates every seven-element family of triples of labels 0 to 7 with no repeated pair. It chooses in lexicographic order and deletes only later triples sharing a pair with the current choice. This is exhaustive because each family has exactly one increasing order. It then applies all permutations of the labels to each representative below. The disjoint orbits exhaust the generated 22,080 families.

| Type | Triple strings | Labelled families |
|---|---|---:|
| A | 012 034 056 135 146 236 245 | 240 |
| B | 012 034 056 135 146 236 247 | 5,040 |
| C | 012 034 056 135 146 237 457 | 10,080 |
| D | 012 034 056 135 147 246 257 | 6,720 |

The four points with labels 0, 1, 3, 6 have no collinear triple in any row. Up to an invertible linear transformation and nonzero rescalings of the representatives we may take
\[
 v_0=(1,0,0),\qquad v_1=(0,1,0),\qquad
 v_3=(0,0,1),\qquad v_6=(1,1,1).
\]
Indeed the first three form a basis in which all coordinates of the fourth are nonzero. The transformation also carries the putative signed configuration and its line sums. Write \(ij\) for the projective line through the corresponding two points. Let
\[
 c=(-1,-1,0),\qquad e=(1,0,1),\qquad h=(0,1,1).
\]
These are the three diagonal points \(01\cap36,03\cap16,06\cap13\), respectively. In all four cases \(v_5=h\).

- A requires \(v_2=c,v_4=e\) and collinearity of \(c,e,h\), whose determinant has absolute value 2. This is impossible.
- B requires \(v_2=c,v_4=e,v_7=c+t e\). A missing infinite parameter would give \(v_7=e\), which is excluded. Values \(t=0,\pm1\) cause coincidence or an additional triple. In the basis \((c,e,h)\) the four frame points are exactly the projective classes of the sign vectors with three entries \(\pm1\). Changing a coordinate sign or exchanging the first two coordinates preserves this set, the three coordinate points as a set and the line through \(c,e\). Relabelling them reduces \(t\) by sign and reciprocal to \(0<t<1\).
- C requires \(v_4=e, v_7=h+t e, v_2=01\cap37=(-t,-1,0)\). An infinite parameter would coincide with \(e\). Values \(t=-1,0,1\) are excluded. For instance at \(t=1\) the extra triple 236 appears.
- D requires \(v_4=(1,0,t)\) on 03, \(v_2=01\cap46=(1-t,-t,0)\) and \(v_7=14\cap25=(t-1,t^2,t(t-1))\). An infinite parameter would coincide with \(v_3\). Values \(t=0,1\) are excluded.

All displayed intersections are forced because two different marked lines cannot share two labels. The code verifies the excluded finite endpoints directly by extra zero determinants, also detecting coincidences. In each remaining interval the code checks the exact list of zero determinants and fixed signs of all others.

## 3. Edge equations for a whole interval

For a plane determined by directions \(i,j\) write \(F\) for the labels in it and \([ijk]=\det(v_i,v_j,v_k)\). Each of the two functionals \(\pm[ij\,\cdot\,]\) exposes a polygon with \(2|F|\) vertices. These correspond to the sectors near that functional of the \(|F|\) central planes containing its ray. In the local two-dimensional transverse space the planes give distinct lines through the origin because each pair of directions in \(F\) is independent. The walls between successive sectors give the boundary edges in cyclic order. In particular each direction of \(F\) occurs twice, in opposite positions.

Here is a direct enumeration of the walls of that polygon. Fix \(r\notin F\). For \(a\in F\), a wall of direction \(a\) has entries
\[
 w_k=\begin{cases}
 \tau\,\operatorname{sgn}[ijk],& k\notin F,\\
 \sigma\,\operatorname{sgn}[ark],& k\in F,
 \end{cases}\qquad \tau,\sigma\in\{-1,1\}.
\]
Indeed add an infinitesimal multiple of the second functional to the first. For each fixed \(\tau\), varying \(a,\sigma\) yields precisely the \(2|F|\) walls. Identical sign strings across polygons must use the same edge and scale. Every wall occurs this way because a two-dimensional chamber wall in this essential central arrangement has a boundary ray on another central plane.

On a quadrilateral, opposite edges have equal scale by closure in two independent directions. On a hexagon, take edges of different directions \(a,b\) and let \(k\) be the remaining label. If their entries at \(k\) differ, they lie two steps apart around the boundary. Indeed adjacent walls have identical sign at the direction not yet crossed, opposite walls have the same direction, and the three distinct directions repeat cyclically. The three consecutive edges have directions \(a,k,b\). The chord joining the endpoints of this three-edge path must be parallel to \(v_k\). Its first endpoint has a partner along \(v_k\) which stays on the polygon since the exposing functional kills \(v_k\). The two neighbors are on other directions. Each displacement to a vertex two steps away is a combination involving a nonzero coefficient on another direction besides \(v_k\). Only the opposite vertex remains. Taking determinants with \(v_r,v_k\) therefore forces
\[
                      \frac{\lambda_b}{\lambda_a}
                        =\frac{|[ark]|}{|[brk]|}.
\]
The subscripts here denote the particular edges just compared. This inference uses the full pairing property even at nonadjacent vertices.

Form a graph on wall labels with the above scale ratios on its directed arcs. For 14 marked planes there are 70 wall labels, with 224 directed comparisons from 14 quadrilaterals and 14 hexagons. In each component choose a root. Traversing a spanning tree fixes every scale as a positive rational function times its root scale. Any inconsistent second path rules out that interval if the mismatch has strict sign throughout it.

## 4. Exact signs and remaining partners

Use \(y>0\) and substitute the indicated surjections onto the allowed intervals. The checker scales each vector by a positive power of the denominator sufficient to give integer polynomial coordinates. The signs of nonzero determinants follow by reading coefficient lists. A polynomial with all coefficients nonnegative and at least one positive is positive everywhere on this parameter domain. The negative version follows by negation. A mixed coefficient list certifies neither sign and cannot be used to reject a case. Tree propagation multiplies polynomials in numerators and denominators. Denominators remain strictly positive. Each strict comparison below is a cross-multiplied difference with coefficients of one weak sign and at least one nonzero. Only one strict comparison is needed for an exclusion. Counts are directed, with no claim that the contradictions are independent.

| Type | Parameter \(t\) | Component sizes | Strict comparisons |
|---|---|---|---:|
| B | \(y/(1+y)\) | 20, 50 | 0 |
| C | \(-1-y\) | 70 | 20 |
| C | \(-y/(1+y)\) | 70 | 20 |
| C | \(y/(1+y)\) | 20, 50 | 20 |
| C | \(1+y\) | 20, 50 | 20 |
| D | \(-y\) | 70 | 16 |
| D | \(y/(1+y)\) | 70 | 18 |
| D | \(1+y\) | 70 | 20 |

Only B requires a further step. Its scale equations have zero polynomial discrepancies. Write its two unknown root scales as \(L_0,L_1>0\). Clear the denominators on all edges by multiplying every position by their common positive product. Construct the chamber graph from wall strings by replacing the single zero by the two signs. Place the vertex
\[
                   u=(-,+,-,-,-,-,-,-)
\]
at the origin. Traverse edges in the orientation specified in §1, subtracting for reverse steps. Each displacement to a vertex \(v\) then has the form \(L_0 P_v(y)+L_1 Q_v(y)\) with integer vector polynomials. The routine partners checks the 44 vertices, connectivity, and equality of all polynomial vectors when reached by multiple paths. These expressions are forced for any actual vertices after translation and common scaling.

A partner of \(u\) along direction 7 must have plus in position 7 and opposite parity. There are eleven candidates. For each, one coordinate of
\[
             L_0(P_v\times v_7)+L_1(Q_v\times v_7)
\]
has two polynomial coefficients of the same weak sign with at least one strict throughout \(y>0\). In lexicographic order of the candidates with minus preceding plus, the first such zero-based coordinate indices are \(0,2,0,0,0,2,0,0,0,0,0\). Hence none of the eleven displacements is parallel to direction 7. This last obstruction is stronger than checking the edge equations alone. It proves the proposition.

## Scope and controls

The finite proof uses the combinatorial orbit check and coefficient signs returned by code/rigid44.py. Neither symbolic factorization software nor samples of the parameter are required to replay it. The separate special example in edge44.md attains the required chamber and parity counts and fails a short edge loop. Family B is a control against an inference from edge compatibility to global matching. The stronger result here treats exactly seven triple lines and no four-point line, in three-space. No claim about all special planar eight-direction schedules follows.

## Polynomial certificates for both mechanisms

Run `python3 -E -B code/rigid44.py` to recompute both tables and require byte equality. Adding `--emit` writes the regenerated tables before checking. The two modes produce identical output. In each table a polynomial is a space-separated list of integer coefficients in increasing degree in \(y\). A single zero denotes the zero polynomial. Signs are encoded as −1, 0 or 1. Label strings starting with w are walls, with the zero in the marked direction. Those starting with c are chambers. The eight characters after the prefix are in label order 0 through 7. Paths contain consecutive labels separated by spaces.

- `data/comparisons.csv` records all 134 directed comparisons certified strict across the seven intervals of C and D. Both paths begin at the same wall and end at the same wall. A step uses the ratio of the second scale to the first in §3. For each path the table records the numerator and positive denominator of the product in traversal order. The discrepancy is numerator1 times denominator2 minus denominator1 times numerator2. Its coefficient sign excludes equality on the entire indicated interval under the substitution in §4.
- `data/partners.csv` records all eleven candidates for type B. The first two columns identify the chosen roots defining the positive scales \(L_0,L_1\). Each chamber path starts at the designated vertex and ends at the candidate. The component index is zero-based. The two polynomials are the coefficients of \(L_0,L_1\) in that component of the cross product after the common denominator clearing in §4. Their signs exclude cancellation. The program obtains the vector coefficients by adding the forced edge vectors along these paths and checks every other chamber adjacency for consistency.
