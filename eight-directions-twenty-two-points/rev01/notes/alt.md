# An exclusion through 22 by omitting two slopes

This appendix uses the rational lift, determinant, pair and Gram inequalities of the main text. The first proof avoids the three-dimensional lift, independence of six prescribed derivatives, permutation-cycle estimates and profile enumeration. The first proof is a hand argument. A finite alternative at the end tests the two sides of every binary slice simultaneously. Both concern a hypothetical minimal collision after cancellation at algebraically independent slopes. All counts include multiplicities unless stated otherwise.

## 1. A single choice of derivative order

Write \(1\le p_1\le\cdots\le p_8\) for the eight rational kernel dimensions. Let \(R\) be the dimension of the rational span, \(S=\sum p_i\), \(U=S-R\), \(b_i=R-2p_i\), \(T=8R-2S\) and \(F\) the cumulative binary digit count from 0 up to, and excluding, its argument. We use
\[
 5\le R\le21,\qquad L_R=4R-\lfloor\sqrt{28R}\rfloor\le S\le R+F(R),
 \qquad R-10\le p_i+p_j\le R\quad(i\ne j),
\]
\[
 G=\sum_i (b_i)_+^2 \le W=22R-T^2/14 .
\]
Here \(T>0\) throughout. The inverse used for the inequality is at size 22, even when fewer labels remain. No maximal-rank assumption on the whitened frame is made.

Use a greedy derivative order with slopes \(1,\ldots,6\) first, then all auxiliary parameters, then slopes 7 and 8 at order one. The last two slope derivatives are always rejected. For clarity, in a polynomial argument \(v\) write \(P(v)=a+vb\) for a generic solution of the rational system with nodes \(z_i\) and auxiliary parameters giving the coefficients of a solution basis. At each kernel \(A_i\) one has \(a=-z_i b\) on restriction and \((\partial_jP)(z_i)|_{A_i}=-[j=i]b|_{A_i}\) for the node derivatives. For either \(q=a\) or \(q=b\) choose scalars \(\gamma_i\) satisfying
\[
        -\gamma_i b|_{A_i}=(z_i-t)q|_{A_i}.
\]
This is possible with \(\gamma_i=(z_i-t)z_i\) or \(\gamma_i=-(z_i-t)\), respectively. Here \(t\) stays independent of \(v\). Then
\[
        \sum_i\gamma_i(\partial_iP)(v)-(v-t)q
\]
solves the homogeneous rational constraints and hence lies in the auxiliary derivative span over the coefficient field extended by \(t\). Evaluation at \(v=t\) gives two relations with determinant on indices 7 and 8 equal up to sign to \((z_7-t)(z_8-t)(z_7-z_8)\ne0\). Further relations are allowed. This formal elimination is related to Zhao v1, Supplement S2 Lemma 2.2 and the projective change in main §5.3.

The first slope is retained. Indeed if \(\partial_1P=f(t)P\), restriction to rational witnesses in two distinct kernels shows that multiplication by \(f\) preserves the space of polynomials of degree at most one because the two witness polynomials span it. Hence \(f\) is constant in \(t\), impossible at the first witness. The retained multi-indices form a lower ideal with \(R\) terms, so all successors of the omitted indices are absent. Let \(q\) now denote the number of active slopes. Then \(1\le q\le6\) and
\[
             U\le\sum_{i=1}^6 \min(p_i,e_i),
\]
where \(e_i\) counts terms using that slope. A term's exponent contributes only through its positivity.

## 2. Elementary integer estimates and few active slopes

For any group of \(k\) of the \(b_i\) with sum \(t\), a lower bound for its contribution to \(G\) is \(H(k,t)\), obtained by making its entries as equal as possible subject to their parity being that of \(R\). Explicitly choose \(l\le t/k\) largest of that parity, and set
\[
    j=(t-kl)/2,\qquad H(k,t)=(k-j)(l_+)^2+j((l+2)_+)^2 .
\]
Moving two units from a larger to a smaller entry whenever the gap is at least four proves the bound by convexity. The same formula defines a convex function for real \(t\) by interpolation, since it is \(k\) times the piecewise linear interpolation of the positive-part square evaluated at \(t/k\). Thus
\[
                 H(k,t)+H(8-k,T-t)
\]
is minimized at \(kT/8\) by Jensen's inequality and is nondecreasing away from the center on either side. We can substitute a lower bound for \(t\) above this center or an upper bound below it. Already \(H(8,T)>W\) in four rows.

| \(R,S\) | \(H(8,T)\) | \(14W\) |
|---|---:|---:|
|7,14|104|1372|
|13,33|184|2560|
|16,43|228|3164|
|19,53|272|3736|

**At most four active slopes.** As the first is active, \(U\le p_1+p_4+p_5+p_6\). Write \(d=p_2+p_3\). Then \(d+p_7+p_8\le R\), so \(S\le 3d/2+5(R-d)/2=5R/2-d\). Already \(L_R>5R/2-2\) at \(R\ge9\), since \(L_9=21>20.5\) and \((3R/2+2)^2>28R\) for \(R\ge10\). For the other ranks the following direct estimates suffice.

- At \(R=8\), \(S=18,d=2\) and equality forces the profile \(1^3,3^5\), using exponents for repetitions. Here \(G=128>120=W\).
- At \(R=7\), \(S\ge15\) forces \(d=2\). Then \(p_7+p_8\le5\) and \(p_7\le2\), so \(S\le3+3\cdot2+5=14\).
- At \(R=6\), \(S\ge12\) gives \(d\le3\). If \(d=3\), then \(p_7+p_8\le3\) contradicts \(p_7\ge p_3\ge2\). Thus \(d=2\) and \(p_7+p_8\le4\). With three initial ones, reaching 12 requires \(p_7=p_8=2\) and at least four ranks of two.
- At \(R=5\), \(d\ge3\) would imply \(p_7+p_8\le2\) with \(p_7\ge2\). Thus \(d=2\), \(p_7+p_8\le3\) and \(S\ge9\) force \(1^7,2\).

The last two possibilities are eliminated in §3 below.

**At most five active slopes.** Now \(p_2+p_7+p_8\le R\) by deleting the smallest rank except for the mandatory first one. More explicitly \(U\le p_1+p_3+p_4+p_5+p_6\). Thus
\[
 S\le 2p_2+3(p_7+p_8)\le 3R-p_2,
 \qquad b_1+b_2\ge 4S-10R.
\]
This excludes \((16,45)\) and all \(R\ge17\). For the six starting pairs below take \(k=2,\ t=4S-10R>T/4\). The second column is the lower bound \(H(2,t)+H(6,T-t)\).

| \(R,S\) | lower bound | \(14W\) |
|---|---:|---:|
|16,45|260|3484|
|17,47|264|3472|
|18,50|296|3608|
|19,53|344|3736|
|20,57|452|4044|
|21,60|504|4164|

For a direct check covering all larger \(S\) at each fixed \(R\), the continuous lower bound \(t^2/2+(T-t)^2/6\) suffices. Both group averages here are nonnegative, so the bound follows by convexity. Its excess over \(W\) has derivative \(6t-16T/7\) with respect to \(S\), positive at the six starting pairs and increasing thereafter. Its starting excesses multiplied by 42 are checked in alt.py. Consequently \(q=6\) is forced for \(R\ge17\), solely from the one order chosen above.


## 3. The small-rank conclusions

At \(R=6\) take four rank-two kernels. The evaluation map on covector polynomials of degree at most one, restricted at the four respective nodes to these kernels, is onto the eight-dimensional target. Specialize the first pair of nodes to zero and the second pair to one. The two restrictions at each chosen value can be prescribed independently since the two rational kernels intersect trivially. Interpolate the prescribed covectors linearly. An onto minor at the specialization gives one over the function field. Yet the span over the coefficient field of \(P\) and its eight slope derivatives has image in a line in each kernel dual by the differentiated identities. Its dimension is at most \(12-8+4=8\). The nine polynomials are independent over this field by evaluation at one witness in each kernel, a contradiction.

At \(R=5\), choose rational generators of the seven rank-one kernels. Their real rank equals their rational rank. Any rational span of dimension \(d\) contains generators for at most \(2d-1\) distinct slopes, by normalizing a nonzero entry of the physical two-row map on a rational basis of that span and taking transcendence degrees. The seven generators thus have rank at least four.

The central hyperplanes normal to these generators give at most 44 chambers in the real dual space. Indeed a generic functional in each chamber has a unique maximizing site of the signed support. For each generator the site has an opposite partner along that direction. The strict inequality to the chosen partner determines the sign of the functional on the generator. The same maximizing site cannot therefore occur in two chambers.

We prove a lower bound of 48. Work in the essential rank \(d\), quotienting out the common kernel. A basis gives \(2^d\) chambers. Each further distinct hyperplane adds at least \(2^{d-1}\), since the restrictions of the old hyperplanes to the new one have spanning normals and each open chamber on it splits a different old chamber by convexity. At rank five this gives \(32+16+16=64\).

At rank four choose four basis generators and write the three extras in this basis. All have support at least two. We can choose the basis so that one extra \(x\) has support at least three. Otherwise the three extras have distinct two-element supports because four generators cannot lie in a rank-two span. Two supports meet. Exchange their common basis coordinate vector with the first extra. In the new basis the second extra then has support three.

Insert \(x\) first. Restricting the four basis hyperplanes to its hyperplane gives four distinct hyperplanes of rank three since no two basis vectors become proportional modulo \(x\). This adds at least \(8+4=12\) chambers. If another extra has support at least three, it also adds at least 12. Otherwise both other extras have support two. For such an extra \(y\), projection modulo \(y\) gives three distinct basis directions. If \(x\) projects to one of these directions, its support must be contained in the union of the support of \(y\) and one additional position. Since \(x\) has support at least three, it then has support exactly three, containing the support of \(y\). This cannot hold for both remaining extras. Otherwise the three basis positions of \(x\) contain six generators in dimension three, exceeding five. Hence one more insertion adds at least 12 and the last at least 8. In total there are at least \(16+12+12+8=48\) chambers, again impossible.

## 4. Binary faces

Replace each exponent by the set of positions of its binary ones, distinguishing the source coordinates. Deleting any bit decreases its exponent, so the encoding gives a hereditary set family of size \(R\) containing the empty set. Let \(B'\) sum the face sizes. Then \(B'\ge U\), including with auxiliary variables and repeated powers. Each active variable contributes at least its first bit as a vertex. Thus the number \(m\) of vertices is at least \(q\ge5\) by §§2–3.

**A four-face.** Its sixteen subsets leave \(h=R-16\le5\) other sets. Group these by their intersection with the four-face. In a group with \(g\) members the outside parts, with the empty set adjoined, form a hereditary family of size \(g+1\). The outside bit count is at most \(F(g+1)\). The bounds for \(g=0,\ldots,5\) are \(0,1,2,4,5,7\), superadditive on this range. The original coordinates represented by the four bits together have capacity at most \(p_3+\cdots+p_6\), even if some coincide or are auxiliary. Thus
\[
 U\le p_3+\cdots+p_6+F(h+1)
 \le \left\lfloor 2(U+10)/3\right\rfloor+F(h+1)
\]
using the pair bound on \(p_1+p_2\) and averaging the last six ranks. At \(R=16,\ldots,20\) and \(S=L_R\), the right sides are \(24,27,30,33,36\) against \(27,30,32,34,37\), respectively. Increasing \(S\) cannot close the gap. At \(R=21\) only \(S=60,61,62\) pass. Here \(p_3+\cdots+p_6\ge U-7\) forces each of \(p_7,p_8\) to be at least \(\lceil(U-7)/4\rceil\). Consequently \(p_1+p_2\le12,10,10\), respectively. Using §2 on \(b_1+b_2\ge18,22,22\) gives \(G\ge312,344,328\), respectively, whereas \(14W=4164,4352,4532\). All fail.

**No four-face.** Let \(e,t\) count the edges and triple faces. Then
\[
 m+e+t=R-1,\quad B'=2(R-1)-m+t,\quad
 t\ge S-3R+2+m,\quad e\le 4R-S-3-2m .
\]
Each triple uses a distinct graph triangle. The triangle bounds for zero through nine edges are
\[
                     0,0,0,1,1,2,4,4,5,7.
\]
Delete a vertex of positive degree one or two, losing at most zero or one triangle, to prove the bounds successively. If all nonisolated vertices have degree at least three, then through seven edges only \(K_4\) is possible. At eight or nine edges and five nonisolated vertices use \(K_5\) with two edges or one edge deleted. With six nonisolated vertices there must be nine edges and every degree is three. A vertex on three triangles would force a \(K_4\) component, impossible as two vertices remain. Thus there are at most four triangles.

For \(m\ge7\) we have \(e\le7\). For \(R\le16\), \(e\le4\) and \(t\ge2\). For \(R\ge17\), \(t\ge5\). These follow by setting \(S=L_R,m=7\) and all contradict the triangle bounds. Hence \(m=5,6\). For \(m=5\), §2 forces \(R\le16\) and excludes \((16,45)\). For \(m=6\), the arithmetic below forces \(R\ge17\), so §2 gives \(q=6\). In both cases \(m=q\). Every active slope uses one bit label, all powers are square-free and there are no auxiliary labels. Each vertex frequency is therefore exactly one plus its degree plus its number of selected triangles.

## 5. The last small graphs

The following list uses only the scalar intervals, the four uniform Gram exclusions, the active-slope restrictions for \(m=5\), and the edge and triangle bounds. For each \(m,R,S\) run over \(0\le e\le\min\{\binom m2,4R-S-3-2m\}\) and require \(0\le R-1-m-e\) at most the triangle bound for \(e\). At \(m=5\) and \(R\le16\), the largest eligible \(e\) is seven. At \(m=6\) the largest is nine. The last two columns follow from §2. The requirement \(p_j\ge a\) would give an upper bound \((9-j)(R-2a)\) on the sum of the last \(9-j\) values of \(b_i\), below the group center. In every row fourteen times the lower bound exceeds \(14W\).

| \(m\) | \(R,S\) | \((e,t)\) | impossible | lower bound on \(G\) | \(14W\) |
|---:|---|---|---|---:|---:|
|5|10,24|(3,1)|\(p_6\ge4\)|152|2056|
|5|11,27|(4,1)|\(p_4\ge4\)|168|2232|
|5|12,30|(5,1)|\(p_6\ge5\)|192|2400|
|5|13,34|(5,2)|\(p_6\ge6\)|224|2708|
|5|14,37|(6,2)|\(p_6\ge6\)|220|2868|
|5|15,40|(6,3), (7,2)|\(p_6\ge6\)|224|3020|
|5|15,41|(6,3)|\(p_6\ge7\)|248|3176|
|5|16,44|(6,4), (7,3)|\(p_6\ge7\)|248|3328|
|6|17,47|(6,4)|\(p_3\ge7\)|344|3472|
|6|18,50|(7,4)|\(p_3\ge7\)|296|3608|
|6|20,57|(8,5)|\(p_6\ge9\)|332|4044|
|6|21,60|(9,5)|\(p_6\ge9\)|336|4164|

We show that the impossible inequalities are necessary. The total frequency excess above the assigned ranks is at most \(B'-U\). This is zero except for \((R,S,e)=(15,40,6),(16,44,6)\), where it is one.

- At ranks 10 and 11 a triangle forces three frequencies at least four. For rank 11 this needs \(p_4\ge4\) because the active ranks are chosen from the first six. At rank 12 two extra edges force at least one triangle vertex to have degree at least three, giving frequency five. At ranks 13 and 14, or rank 15 with seven edges, two triangles on five vertices have a common vertex of frequency at least six.
- Three triangles on six edges require \(K_4\). Two triangles with only one common vertex already use six edges with no third triangle. If they share an edge, the only possible sixth edge creating a third triangle completes \(K_4\). With three of its triangles selected the four frequencies are \(6,6,6,7\), with all four selected they are \(7,7,7,7\). Thus even the two rows with one unit of slack fail.
- At rank 16 with seven edges and three triangles some frequency is at least seven. This holds if a vertex lies on all three triangles. Otherwise their nine incidences distribute as \(2,2,2,2,1\). The first four vertices have degree at least three, the last at least two. Since the total degree is fourteen these degrees are exact. The two neighbors of the last vertex are then the endpoints of the missing edge in the graph on the other four vertices. This makes its triangle impossible.
- At ranks 17 and 18 the four triangles require \(K_4\). With seven edges a vertex of degree two would leave at most two triangles on five edges, hence at most three upon restoration. Removing a vertex of degree one, if present, reduces to the six-edge case. Otherwise minimum positive degree at least three gives \(K_4\) directly. Thus four frequencies are at least seven.
- At ranks 20 and 21, five triangles on six vertices with eight or nine edges force frequency at least nine. A vertex of minimum degree has degree at most two by the cubic case above. If its degree is two, its deletion leaves at most seven edges with at least four triangles. They form \(K_4\), and the fifth selected triangle uses the deleted vertex and an edge with at least one endpoint in this clique. That endpoint has frequency at least \(7+2=9\). If the degree is zero or one, all five triangles remain on five vertices with at most nine edges. With eight edges they require deletion of two incident edges from \(K_5\). Each universal vertex then lies in four triangles and has frequency nine. With nine edges, every selected triangle uses at least two of the three universal vertices. At least one of them is on four selected triangles, again sufficient.

This proves the exclusion, using the projective relations to omit two slopes without any requirement on the dimension of the relation space.


## 6. A second test by two-sided binary slices

This independent finite route uses §1 and the small-rank arguments of §3. It omits the graph bounds and §§2, 4–5 except for the definition of the bit encoding. The executable bitslice.py gives the full test. The binary frequencies in this section are distinct from the frequencies of the original variables when powers occur.

Consider a hereditary binary family with \(n\) terms, \(m\) active bits and sorted positive bit frequencies \(v\). With no bits it must consist of the empty set. Otherwise \(m<n\le2^m\), \(\sum v_i\le F(n)\), and \(v_i\le\min(\lfloor n/2\rfloor,n-m)\). The last bound follows by deleting bit \(i\) injectively from faces containing it, and by the absence of that bit from the constant and all other singletons.

For every distinguished bit with frequency \(e\), let \(y\) be \(v\) with this entry removed. The positive half with the bit deleted is contained in the zero half. Write \(w\) for the frequencies of the other bits in the positive half, including zeros. Then the frequencies in the zero half are \(y-w\), all positive, and
\[
 0\le w_j\le\min(\lfloor y_j/2\rfloor,\lfloor e/2\rfloor),\quad
 e-1\le\sum w_j\le F(e),\quad \sum(y_j-w_j)\le F(n-e).
\]
The lower bound counts the nonempty faces in the positive half. Test each half recursively on the sorted positive entries, at sizes \(e,n-e\), respectively. Each \(e\) must admit some \(w\) passing both tests. Coordinate permutation allows equal choices of \(e\) to be checked once and \(w\) to be sorted inside each class of equal \(y_j\). The tests decrease size and are necessary by induction. They may allow incompatible children, which weakens exclusion safely.

At \(n=R\) enumerate all \(m=1,\ldots,R-1\). There are at most \(k=\min(m,6)\) active slopes, including the first one. Their sorted ranks padded on the left with zeros are componentwise bounded by \(c\), consisting of \(p_1\) and the largest \(k-1\) of \(p_2,\ldots,p_6\). Thus \(\sum c_i\ge U\). For each \(0\le j\le k\) require
\[
            U\le \sum_{i=1}^{m-j} v_i +\sum_{i=k-j+1}^k c_i .
\]
Indeed the largest \(j\) bits involve at most \(j\) distinct slope variables. Charge the total capped frequency of these variables to the last \(j\) capacities. All remaining slope contributions are bounded by the counts of the remaining bits. This also covers repeated powers and auxiliary variables.

The code enumerates all positive sorted profiles satisfying the basic scalar, pair and Gram inequalities. For fixed length and sum, each next entry ranges from the larger of its lower bound and the sum minus the maximal possible tail, through the smaller of its upper bound and the floored remaining average. This gives every sorted tuple exactly once. The same rule enumerates bit vectors of total between \(U\) and \(F(R)\), with the frequency bounds above. The binary-vector column in the log counts vectors for sizes with at least one profile passing the capacity sum test, after recursive checks but before the joint \(j\)-tests. The only remaining profiles are \(1^7,2\) at \((5,9)\) and \(1^4,2^4\) at \((6,12)\). Section 3 eliminates both. In particular \((4,6,6,6,6)\) at size 16 passes every scalar slice bound for total 28 but fails this recursive test as a bit vector. The enumeration separately checks families with more bits, so this negative control alone need not say anything about exponents greater than one.

