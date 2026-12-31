# A separate exclusion through twenty-one using only the elementary first-derivative count

This appendix uses the rational-span, determinant and matching estimates from the main text. It does **not** require a stronger first-derivative independence theorem, the cycle bound, or the census of sorted rank vectors. The finite arithmetic uses 42 scalar pairs, the small tables below and explicit graph checks on at most five vertices. A separate checker, alt.py, recomputes the tables with integer arithmetic.

## Common setup and the priority order

After cancellation let \(R\) be the rational dimension and write the eight kernel dimensions as \(p_1\le\cdots\le p_8\), with \(S=\sum p_i\). Define
\[
 U=S-R,\quad b_i=R-2p_i,\quad T=\sum b_i,\quad
 W=21R-T^2/13,\quad G=\sum_i(b_i)_+^2.
\]
Use the scalar bounds \(5\le R\le20,\ T^2\le104R,\ S\le R+F(R)\), with \(T>0\) on this range, and \(G\le W\). Here \(F(R)\) sums the binary digit counts from zero to \(R-1\).

Use **one** graded greedy derivative order throughout, taking slope derivatives in ascending rank order before the auxiliary variables. Among the first \(q\) slope derivatives at least \(\lceil(q+1)/2\rceil-1\) are retained. Indeed, these derivatives together with \(P\) are independent over \(K\) by the witness evaluations, and projection to \(d\) pivot coordinates can contain at most \(2d\) independent polynomial vectors of degree at most one. The derivative of the very first slope is retained as well. If it were \(f(t)P\), multiplication by \(f\) would carry the two independent witness polynomials \(P(t)w_i\) into the space of polynomials of degree at most one. This forces \(f\) constant in \(t\), contradicting the witness test.

The first, second, third and fourth active slope indices thus occur no later than positions \(1,4,6,8\). If there are five, they occur no later than \(1,4,6,7,8\). If \(e_i\) counts terms using slope \(i\) in the resulting size-\(R\) lower ideal, the determinant bound gives
\[
 U\le\sum_i\min(p_i,e_i).
\]
In particular this sum is at most \(p_1+p_4+p_6+p_8\) for four active slopes, or \(p_1+p_4+p_6+p_7+p_8\) for five. There are at least four.

Encode each exponent by the positions of its binary ones, distinguishing bit labels of different variables. This is an injective encoding by a family closed under subsets. Its size sum \(B'\) is at least \(\sum e_i\), including in the presence of auxiliary variables and powers. A bit label is a vertex, and a face of size four already occupies sixteen terms with its subsets. There is no face of size five.

## Arithmetic used throughout

For positive integer \(c\) put \(\delta_c=1\) if \(c\) and \(R\) have opposite parity and zero otherwise. Then
\[
 (b_i)_+^2 \ \ge\ 2c b_i-c^2+\delta_c .
\]
For \(b_i\ge0\) complete the square, and for \(b_i<0\) the right side is negative. When the parities differ and \(c\ge3\), equality occurs only at \(c-1,c+1\) and any other allowed integer costs at least eight more. When they agree the next cost is at least four for \(c\ge2\). The uniform bound with the indicated \(c\) gives the following checks. In the forced rows use also \(\sum b_i=T\). Exponents in profiles denote multiplicities.

| \(R,S\) | \(c\) | lower bound for \(G\) | \(13W\) | conclusion |
|---|---:|---:|---:|---|
| 9,21 |4|120|1557|excluded|
|14,37|5|188|2378|excluded|
|17,47|6|224|2877|excluded|
|6,12|3|80|1062|\(1^4,2^4\)|
|7,15|4|88|1235|\(1,2^7\)|
|10,24|4|128|1706|\(3^8\)|
|13,34|4|168|2253|\(4^6,5^2\)|
|16,44|5|208|2768|\(5^4,6^4\)|
|19,54|6|248|3251|\(6^2,7^6\)|

If some \(k\) ranks sum to at least \(q\), their \(b_i\) sum is at most \(x=kR-2q\). Using \(c=a\) on these ranks and \(c=d\ge a\) on the others yields
\[
 G \ \ge\ 2dT-2(d-a)x-k(a^2-\delta_a)-(8-k)(d^2-\delta_d).
\]
The following rank sums are therefore impossible. Each row compares the bound to \(W\), with no approximation.

| \(R,S\) | \(k,q\) | \(a,d\) | lower bound | \(13W\) |
|---|---|---|---:|---:|
|18,51|4,31|3,9|284|3150|
|18,52|4,32|3,9|272|3314|
|19,54|4,31|4,8|280|3251|
|19,55|4,32|4,8|264|3423|
|20,58|4,33|3,7|280|3524|
|18,51|1,9|1,7|252|3150|
|18,51|2,16|3,7|252|3150|
|19,55|2,18|2,6|272|3423|
|20,58|3,25|3,7|272|3524|

A further useful bound for at most five active slopes follows if four of them must carry at least \(U-h\). Then
\[
 p_4+p_6+p_7+p_8\ge U-h,\qquad
 b_1+b_2+b_3+b_5\ge 2R-2h .
\]
Using \(b_4\ge b_5\), apply the tangent bound at \(c=(9,9,9,5,5,1,1,1)\). The sum of the squares of these eight centers is 296. Hence
\[
 G\ge 2T+16(2R-2h)-296+8[\,R\ {\rm even}\,].
 \tag{A}
\]
The same conclusion holds when fewer than four active slopes are needed to carry the indicated amount. For \(h=R-16\) and every remaining \(16\le R\le20\), (A) exceeds \(W\). For each fixed \(R\) the smallest gap is at \(S=R+F(R)\) since \(T>0\). Multiplying the five gaps by 13 gives \(400,399,430,261,92\), respectively. For \(h=\max(1,R-15)\) and \((R,S)=(15,41),(16,44),(16,45),(17,48)\), the bounds are \(228,272,268,264\), all strictly above \(W\).

## A four-face

Let \(h=R-16\), so \(0\le h\le4\). If the bit family has at most five vertices, all terms except the \(h\) extra ones are confined to at most four original coordinates, and at most one bit label lies outside the four-face. Consequently at most \(h\) of the capped sum can be supplied by slopes outside those coordinates. Apply (A).

If there are at least six vertices, the extra terms include at least two new singletons. There is no extra triple, since it would require a new singleton, two new pairs and that triple in addition to a second new singleton. Thus \(U\le B'\le32+2h-2\), and the contribution of outside coordinates is at most \(h+1\). To check the latter bound, two different pairs of new vertices would require at least three new singletons and two pairs, beyond the budget of four terms. At \(h=2\) the contribution is at most two. The only possible pairs are therefore the first five rows of the second table, with required rank sums \(q=U-2\) at size eighteen and \(q=U-h-1\) at nineteen and twenty. They are excluded there.

## No four-face

Let \(m,e,t\) count the vertices, edges and triple faces. We have
\[
 m\ge4,\quad m+e+t=R-1,\quad t\ge U-2(R-1)+m .
\]
The triple faces use distinct graph triangles. For \(e=0,\ldots,7\) the maximum triangle counts are \(0,0,0,1,1,2,4,4\). One proof deletes a vertex of least positive degree \(d\), losing at most \(\binom d2\) triangles. Degree at least three everywhere on the nonisolated vertices requires at least six edges, and with six or seven edges it requires exactly four nonisolated vertices forming \(K_4\). The bounds then follow in increasing order of \(e\). For \(8,9,10\) edges on five vertices the bounds are \(5,7,10\), by deleting edges from \(K_5\).

For \(m\ge6\), insert \(m=6\) into the lower bound for \(t\) and the resulting upper bound for \(e\). At fixed \(R\) use the smallest remaining \(S\). The lower bounds on \(t\) for \(R=5,\ldots,20\) are
\[
 2,2,2,2,3,2,3,3,3,4,4,4,5,5,5,6 .
\]
The upper bounds on \(e\) are
\[
 -4,-3,-2,-1,-1,1,1,2,3,3,4,5,5,6,7,7.
\]
All are impossible by the triangle bounds. Increasing \(m\) only worsens the bounds.

Here is the remaining arithmetic. Each interval in the middle column gives all \(S\) passing the preceding scalar tests for \(m=4\). The last column gives the triples \((S,e,t)\) for \(m=5\).

| \(R\) | \(m=4\) | \(m=5\) |
|---:|---|---|
|5|9| |
|6|12| |
|7|15| |
|8|18| |
|9|22| |
|10|24–25|(24,3,1)|
|11|28| |
|12|31–32| |
|13|34–35|(34,5,2)|
|14|38–39| |
|15|41–43|(41,6,3)|
|16| |(44,6,4), (44,7,3), (45,6,4)|
|17| |(48,7,4)|
|18| |(51,8,4)|
|19| |(54,8,5), (54,9,4), (55,8,5)|
|20| |(58,9,5)|

For four active slopes the priority bound requires \(p_2+p_3+p_5+p_7\le R\), that is \(b_2+b_3+b_5+b_7\ge2R\). Because \(b_i\) decrease,
\[
 4(b_1+b_2+b_3)+3(b_4+b_5+b_6+b_7)\ge6(b_2+b_3+b_5+b_7).
\]
Using tangent centers \(5,5,5,4,4,4,4,1\) and omitting the parity improvements gives \(G\ge24R+2T-140\). In the displayed table for **either** \(m\), this exceeds \(W\) at every \(R\ge8\). One can check only the largest displayed \(S\) at each \(R\). The smallest gap is \(4/13\) at \((8,18)\). At \((7,15)\) the forced profile gives \(p_1+p_4+p_6+p_8=7<U\).

Thus every surviving \(m=5\) case has five active slopes. Each corresponds to one distinct bit label. This inference is necessary because equality of ordinary and binary support sums need not prohibit distinct powers of one variable. The bit frequencies now agree with the original slope frequencies. With the two exceptions \((R,S,e,t)=(16,44,6,4),(19,54,8,5)\), one has \(B'=U\) on the listed five-vertex rows. In those rows no frequency can exceed its rank.

* At \((10,24)\) a triangle forces frequency at least four, above every rank. At \((13,34)\) the two triangles must share an edge. Its endpoints have frequency six, above every rank.
* At \((15,41)\), three triangles on six edges force \(K_4\). Indeed two triangles sharing only one vertex already use six edges without a third triangle. Two sharing an edge use five edges, and a sixth edge creating a third triangle must complete \(K_4\). Four triangles on six edges again force \(K_4\), covering both rows of that shape at \(R=16\). Four triangles on seven edges require \(K_4\) plus a pendant edge. Deleting a degree-two vertex would otherwise leave at most two triangles on five edges, with at most one more upon restoration. In each of these cases at most \(\max(1,R-15)\) terms are outside the four vertices of the clique. Apply (A) with \(h=\max(1,R-15)\), also valid for the exceptional row in which \(B'>U\).
* For \((16,44,7,3)\) the forced profile leaves a sum of at most \(5+5+6+6+6=28=U\) on the active slopes. Thus each frequency is at least five. A vertex of degree at most two belongs to at most one triangle and has frequency at most four. Five vertices of degree at least three require more than seven edges.
* At \((18,51)\) delete two edges from \(K_5\). Disjoint deletions give four triangles, all required and all incident to the universal vertex. Its frequency is nine. Adjacent deletions leave five triangles and two universal vertices, each incident to four triangles. Even after omitting one triangle both frequencies are at least eight. Both alternatives violate the second table. At \((19,55)\) five triangles force adjacent deletions with two frequencies nine, also excluded there.
* At \((19,54)\) the forced profile gives \(p_1+p_4+p_6+p_7+p_8=34<U\). At \((20,58)\) the priority bound requires \(p_2+p_3+p_5\le20\). If \(p_3\ge7\), then \(p_1+p_4\le p_2+p_5\le13\). Hence the first five sum to at most 33 and the last three sum to at least 25, excluded by the second table. If \(p_3\le6\) the first three \(b_i\) sum to at least 24. Tangent centers 8 on these and 4 on the others give \(G\ge8T+8\cdot24-3\cdot64-5\cdot16=272>3524/13\).

## Two small dimensions

For \((6,12)\), exactly four directions have rank two. The map taking a covector polynomial of degree at most one to its evaluations on these four kernels at their four nodes is onto the eight-dimensional target. To see this, specialize the nodes to zero for two indices and one for the other two. Each pair of rational kernels has direct sum, so each evaluation on that pair can be prescribed. Interpolate the two covectors. A nonzero minor at this specialization proves surjectivity at algebraically independent nodes. Yet for the span over \(K\) of \(P\) and its eight slope derivatives the image in each kernel dual is confined to one line by differentiated annihilation. This span has dimension at most \(12-8+4=8\), contradicting its dimension nine from the witness evaluations.

For \((5,9)\) there are seven one-dimensional kernels. Take their nonzero rational generators as vectors in the lifted real space. Any \(d\)-dimensional span of such vectors contains generators for at most \(2d-1\) directions by the transcendence argument applied to their rational span. The seven vectors thus have rank at least four and no two are parallel.

The central hyperplanes normal to these vectors divide the dual space into chambers. Each chamber contains a functional with a unique maximizer on the finite support. The maximizer determines its chamber because along each of the seven lines it has a distinct partner on the support. Comparing to that partner fixes the sign of the functional on the corresponding generator. Thus the chamber count is at most \(2n\le42\).

In rank \(d\), a basis gives \(2^d\) chambers and each further distinct hyperplane adds at least \(2^{d-1}\). Indeed the old hyperplanes restricted to the new one have spanning normals and each chamber there splits one old chamber in two, by convexity of the open sign regions. Rank at least five therefore suffices for a contradiction. In rank four choose a basis. An extra vector supported on at least three basis entries gives four distinct spanning restrictions, adding at least \(8+4=12\) chambers if inserted first. With the other two insertions this gives at least \(16+12+8+8=44\). Otherwise the three extras use three distinct basis pairs since no rank-two span can contain four generators. Two pairs share a basis vector. Exchange this basis vector with the extra from the first pair. The extra from the second pair now has support three, reducing to the previous argument.

This closes the scalar list without the cycle calculation or any enumeration of sorted profiles.
