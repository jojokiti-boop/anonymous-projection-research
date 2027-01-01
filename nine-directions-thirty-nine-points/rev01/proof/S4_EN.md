# The induction at fixed slopes and the correction at mass 34

## H0. Quantifiers and order of use

Fix any tuple \(s=(s_1,\ldots,s_9)\) of real slopes algebraically independent over the real algebraic numbers. Let \(P_b(s)\) mean separation of all planar real multisets of size at most \(b\) by the rows \((1,s_i)\). Let \(E_n(s)\) exclude a collision at those rows with disjoint opposite supports, mass exactly \(n\) per sign and a connected pattern of the nine matchings. The induction step is
\[
 P_b(s)\ \land\ E_{b+1}(s)\ \Longrightarrow\ P_{b+1}(s)
 \qquad(34\le b\le38).
\]
Indeed unequal sizes give different report lengths. At the fixed input \(s\), cancel common copies with multiplicity. Choose any bijection within each tied fibre of each row. Each connected component is closed under every matching and hence balanced. A nonempty component is itself a collision at \(s\). By \(P_b(s)\) its mass exceeds \(b\). At size at most \(b+1\) there can therefore be only one such component, of full mass \(b+1\), with no cancelled copies. This is excluded by \(E_{b+1}(s)\).

The base \(P_{34}(s)\) uses D37 Part IV with H1 once and all other required cases. The five local exclusions come respectively from D37 Part V, Parts VI and VII together, Part I at 37, D38 at 38, and Sections 2–13 here at 39. Each uses its own mass hypotheses. No integer specialization enters this induction.

**One lift and its base projection.** Only after fixing a component pattern do we maximize lift rank over admissible realizations. The coordinates, same-sign ties and witnessing independent projection may vary in that maximization. Fix one maximizing lift. Its admissible projection witnesses that each required polynomial in the nodes is nonzero as a rational function of the projection forms. Choosing the forms generically over the lift data gives independent base nodes \(z\). There is no requirement that \(z=s\).

The same lift and base tuple are used throughout its tests. In particular Section 8 formally varies the projection on that lift, giving \(z_i(\epsilon)=z_i+\epsilon c_i\). The sites, \(M,A_i,W_i\) and summation relations among the \(W_i\) stay fixed. A stress generator may vary. In the restricted stress system on fixed algebraic bases a maximal nonzero minor at \(z\) is a unit at \(\epsilon=0\). Larger minors vanish identically as polynomials in the nodes by independence of \(z\). The same pivot thus permits a regular comparison with the base generator, retaining its support by specialization. We use the identities at the common base point. Neither formal variation nor changing a scan order imports a stress from another realization.

The published corrigendum v1.0, pages 2–3, supplies the local replacement below for D37 Part IV S4, stress.tex lines 93–96, including the omitted square. The case \(R=12,13\) remains unchanged. D38 contains the original D37 archive. Reading that embedded copy uses the same corrected step once.

## What fails

In S1, \(b\le34\). For the pair below the trace bound \(3249\le135(b-9)\) forces \(b=34\). At mass 34 per sign consider the S3 words with physical rank \(r=3\), coefficient dimension \(R=15\), matching rank sum \(S=39\). Write their sorted ranks as \(444444456\) and \(444444555\). In the second word a maximum-weight omitted basis need not remove all three fives. With independent \(z_i\), take \(d_i=(-z_i,1,c_i)\) and \(c=(1,2,3,4,5,6,0,0,0)\). For each triple the three coefficients in its determinant are the cyclic differences of its three heights. Only the final triple is dependent. Every maximum-weight basis consists of two fives and one four, giving eighteen choices of weight fourteen, each leaving \(444445\). The two trace comparisons give \(3249\le3375,3525\). Two disjoint triangles realize the numerical frequency list \(444444\), with the empty face and their nonempty subsets making fifteen faces of total degree 24. The incidence frequencies are not the matching ranks. This counterexample refutes the deduction from S2 and the table. It specifies neither actual matching spaces nor a collision.

## H1. The replacement for both paragraphs of S4

Use the single component in S1 and the P6 field \(K\) of the lift and generic projection over the real algebraic numbers. All slope and auxiliary derivatives fix the indeterminate \(t\). Work over \(K(t)\). Let \(J_j\) span the derivatives through order \(j\) of \(P=A+tB\). By P6 and S3 the first, second and third increments are \(6,6,2\). The scan is by increasing degree with additive ties. Appending a variable to a rejected index again gives a rejected index by the product rule. Thus retained indices are downward closed. If \(n_i\) counts retained indices involving slope \(i\) once per index, determinant vanishing at the nodes and total degree give
\[
 24=S-R\le\sum_i\min(n_i,a_i)\le\sum_i n_i
 \le 6+2\cdot6+3\cdot2=24.
\]
The dimensions are intrinsic, so equality holds separately in every such scan. There is no auxiliary or repeated slot in a retained index, and \(n_i\le a_i\), allowing strict inequality.

Give auxiliaries first priority. Their first classes are zero. In \(J_1/J_0\) the classes \(u_i\) of the slope derivatives have relation space the row space of the matrix with columns
\[
 D_i^{\rm rel}=(t-z_i)d_i/\beta(d_i).
\]
Indeed the projection variations give these three relations and the six-dimensional quotient leaves room for no others. Differentiating relations gives a symmetric product \(Q\) into \(J_2/J_1\), since differentiated coefficients give only lower orders. By giving a label first slope priority, its square is the first active degree-two monomial. It cannot be retained. Hence \(Q_{ii}=0\) for **every** label, including labels later omitted.

Scan physical directions in nonincreasing rank, fixing ties. Accept span increases. The number accepted in every prefix equals its rank, which bounds every other basis there. Summing these inequalities with successive weight differences gives maximal weight. The first two are accepted and a third occurs within six by the pencil cap. For both words the six remaining labels \(I\) have ranks at most five. The omitted three columns of the relation matrix are independent, so the classes on \(I\) are a basis.

Put \(I\) after the auxiliaries and before the omitted slopes, in any order, with descending lexicographic priority within degrees. Downward closure leaves six edges and two distinct triangles on \(I\). Sharing a vertex costs a singleton, at least three incident edges and both triangles, at least six occurrences there. Thus the triangles are disjoint and exhaust all six edges.

For each \(i\in I\), make it first on \(I\). The incident scan spans \(Q(u_i,J_1/J_0)\). Indeed the active incident products precede all active nonincident products, auxiliary products vanish and replacing an omitted factor by its active expansion uses earlier monomials. There are exactly two retained incident products. **Only their row dimension two passes between scans.** Now fix a single order. The six selected edges form one basis of \(J_2/J_1\). The two at each vertex span its whole row. Rows in opposite triangles meet in zero because their basis subsets are disjoint. By symmetry every cross product vanishes.

For an omitted \(k\) expand \(u_k=\sum_{i\in I}c_i u_i\). Its zero square gives \(2\sum_{\{i,j\}\ {\rm edge}} c_i c_j Q_{ij}=0\). Edge independence and characteristic zero imply at most one nonzero coefficient per triangle. This yields a nonzero first-order relation on at most three labels, with coefficient one at \(k\). Every six physical columns contain an independent triple and the nonzero column scalings preserve this over \(K(t)\). A nonzero row combination therefore has at most five zeros, requiring support at least four. This proves the repaired exclusion.

**H2. A check without greedy omission.** For either S3 word, a single common vertex forces seven incidences there, and two common vertices force at least six at both. No rank reaches seven and at most one reaches six. Thus sharing is impossible for any omitted basis. On the six labels there are 190 unordered pairs of distinct triangles. Completing their edges to six in every way gives 1,000 families, ten admissible for either word. Allowing a seven or two sixes defeats this particular incidence test. The main repair above needs only a cap of five on its chosen complement.

## T3. Three coordinates in place of the triangle argument

We prove the needed three-coordinate assertion locally using the method in the present D39 §5. This direction of implication requires no theorem at a larger mass. Use a single putative component at mass 34, its maximal physical lift, and the actual coefficient model of D37 Parts II P2, P3, P6, P11 and IV S1. A pencil of six, seven or eight directions would already cost at least \(4\cdot9,3\cdot14,2\cdot21\) per sign, respectively. In particular no improved six-direction estimate is used. Let \(F\) be the field of real algebraic numbers. The spaces \(V,A_i\) of the sites and matching differences are defined over \(F\). Use the field \(K\) generated over \(F\) by the lifted data and generic projection forms \(\alpha,\beta\). Denote the physical map by \(M\), put \(A=\alpha M, B=\beta M\), and let \(D_i=d_i/\beta(d_i)\), \(z_i=-\alpha D_i\). Over \(K\),
\[
 M|_{A_i}=D_i B|_{A_i},\qquad (A+z_iB)|_{A_i}=0.
\]
All derivatives use the independent slopes completed to a transcendence basis of \(K/F\). The P6 full derivative span over \(K(t)\) uses only this model.

With \(D=(D_i)_i\) and \(Z=\ker D\cap\ker(D\operatorname{diag}z)\), any two coordinate forms on \(Z\) are independent and any five span at least three dimensions. Indeed the stacked matrix has rank five on any seven columns. After scaling, its rows evaluate the quadratic forms through the generic projection center in the projective plane. Seven directions impose at least five conditions on all conics. If three are collinear their line is forced and at least two lie off it. Otherwise products of two lines separate any five. A generic center avoids the possible unique conic, proving the rank. Thus \(\dim Z=4\), and the seven-column assertion gives pairwise independence. On any complementary four columns rank is at least three by \(1,z,z^2\), so killing five coordinates leaves dimension at most one.

Consider the stresses
\[
 \mathcal S=\{v\in\bigoplus_i A_{i,K}:\sum_i v_i=\sum_i z_i v_i=0\}.
\]
Dimension is at least \(S-2R+1\) since the map \(v\mapsto(\sum v_i,\sum z_i v_i)\) is annihilated by the nonzero dual pair \((A,B)\). In all differentiations act on matrices on fixed algebraic bases *before* evaluation at \(v_i\). Differentiate the node identities in any slope, insert the components and sum. This gives \(B(v_i)=0\) for each \(i\).

Suppose a nonzero stress vanishes at three indices with independent coordinate forms on \(Z\). Take the least order \(j\ge1\) of a partial derivative of \(B\) detecting any component. It exists since otherwise all derivatives of \(A\) would vanish there by the node identities, contradicting P6. With formal independent constant velocities \(\delta\) on all parameters set \(H_i=(\partial_\delta^j B)(v_i)\). Then \(H\ne0\) by characteristic zero and the multinomial expansion. Minimality implies \((\partial_\delta^j M)(v_i)=D_iH_i\). Applying this map to the two stress equations gives \(H\in Z[\delta]\). Differentiating the node identities \(j+1\) times and summing on the same components gives \((j+1)\sum_i\delta_i H_i=0\). The three zero coordinates force \(H=w h(\delta)\) for a fixed nonzero vector \(w\) in the remaining line of \(Z\). This contradicts the integral domain property since the slope variables \(\delta_i\) are independent.

Consequently, choosing the first two and an independent third among the five smallest ranks, we obtain
\[
 S-2R+1\le \dim\mathcal S\le J-3,\qquad J=a_1+a_2+a_5.
\]
The bound on each component is \(\dim W_i=a_i-1\) because \(B\) is nonzero on that space \(A_i\). Both S4 words would give \(10\le9\). In fact the ranks need only be positive and sorted. For \(\Delta_k=a_k-a_{k-1}\) the coefficients of \(\Delta_2,\ldots,\Delta_9\) in \(S-3J\) are \(2,4,3,2,4,3,2,1\). With \(d=S-2R+1\) the exact slack identity is
\[
 2(3R-6-S)=3(J-3-d)+(S-3J).
\]
Both terms on the right are nonnegative. Thus \(S\le3R-6\), with equality possible only for equal ranks. Here \(39=3\cdot15-6\) is not divisible by nine. This excludes the entire pair at physical rank three without using any retained triangle. A full enumeration of the 3,060 positive sorted nine-tuples of sum 39 gives maximum \(J=12\), attained only at the two S4 words and \(444444447\).

**Scope of T3 at mass 39.** At mass 34 the cost nine for six directions suffices. At 39 the pencil cap uses the stronger cost ten from Section 2. For the numerical comparison put \(u=J-3\). We count readings, keyed by raw index and reading number. Only physical dimension three enters these comparisons.

**Sum bound and equality condition.** Since \(S-3J\) is a positive weighted sum of adjacent differences, uniform ranks are equivalent to \(S=3J\). They do not imply \(S=3R-6\). Equality in the latter bound requires both uniformity and \(d=u\).

\begin{center}
\begin{tabular}{@{}lrl@{}}
\toprule
Condition & Readings & Assigned exit\\
\midrule
\(S>3R-6\) & 206 & K-three\\
\(S=3R-6\), nonuniform & 109 & K-three\\
\(S=3R-6\), uniform & 4 & K-skew\\
\bottomrule
\end{tabular}
\end{center}

Only the first two rows give a contradiction, hence \(206+109=315\). The last row consists of 4648 and 4902–4904, all with \(d=u\). There are also six uniform readings above the threshold and 39 below it.

**Full three-coordinate comparison.** The stronger necessary condition \(d\le u\) fails on 1,419 readings. Its breakdown by the existing exit is as follows.

\begin{center}
\begin{tabular}{@{}lrrr@{}}
\toprule
Exit & Within the 315 & Below threshold & Total with \(d>u\)\\
\midrule
K-three & 315 & 1,061 & 1,376\\
L3 & 0 & 21 & 21\\
N19 & 0 & 6 & 6\\
F10 & 0 & 16 & 16\\
\midrule
Total & 315 & 1,104 & 1,419\\
\bottomrule
\end{tabular}
\end{center}

The 43 readings outside K-three are outside the assigned range of the proposition in Section 5. We compare the numerical condition from its restriction lemma without extending that proposition. For example, row 2551 has \(R=8,\ S=16<18\) and ranks \(111112225\), yet \(d=1>u=0\). Its exit remains L3. No reading changes assignment or counts twice. In particular the 16 F10 readings still enter Lemma F.

Two zero coordinates would not suffice for the polynomial argument. Take independent \(u,v\) in their common kernel in \(Z\). Then \(H=u(v\cdot\delta)-v(u\cdot\delta)\) is nonzero, satisfies the two zeros and \(\delta\cdot H=0\), and belongs to \(Z[\delta]\) even at the same nodes. In fact three **dependent** zeros can fail too. In the formal stacked system take \(z_i=i\) for \(1\le i\le9\), \(D_i=(-i,1,c_i)\) with \(c_i=0\) through index five and \(c_i=i^3\) thereafter. Every seven columns have stacked rank five, but the first six have rank four. Thus coordinates 7, 8 and 9 restrict to rank two on \(Z\), and the same construction works. These formal solutions need not arise by differentiating a map. The latter example uses special nodes only to test the linear implication.

\clearpage

## Where the correction enters

|Mass|Zero-based pair|Local route|
|---|---|---|
|34|24, 25|D37 IV S4 in stress.json|
|35|72, 73|D37 V N4 in next.json|
|36|205, 206|D37 VI P7.5. Parallel table uses skew|
|37|469, 470|D37 branches536.csv, skew|
|38|1212, 1213|D38 readings1452.csv, K / stress|
|39|4193, 4194|D39 readings5157.csv, K-three|

For 35 through 39 the immediately preceding row at each mass is \(444444447\), absent at 34. In Part VI raw.json the leading 5 tags physical rank three with cap five. It is not a physical rank. The later ledgers use 3. All the listed keys have one reading where a reading table is supplied.

The original conclusion at line 96 is reproved in H1. It uses only disjoint triangles, row spanning, zero squares and the first-order support bound. S5–S8 start with no cubic increment. S9 is a separate lower construction. Part V N1 invokes the through-34 result to force mass 35. N4 line 70 calls only the scalar-support argument of S4 line 91, and line 72 uses the six-incidence obstruction itself. Its one-cubic case chooses individual fours using its own rank counts. Part VI P7.5 again uses the six-incidence bound for two triangles. Its one-triangle cases and P7.6 have their own hypotheses. The subsequent skew and three-coordinate tests apply to the actual ranks and do not assume six fours. The lower construction is independent of this repair.

A nearby statement in D37 Part I §3, `paper/reduction.md` line 45, uses a largest active cap of four in a **seven-bit** merger. The eight relevant mixed readings of the 37 ledger are at indices 397, 398, 405, 406, 426, 427, 448 and 449. In each case the seventh sorted rank is four, a valid upper bound after greedy omission of the top two. The first six have \(R=14,S=34\), the last two \(R=15,S=37\). None has the six-bit profile and sum 39 in S4. D38 keeps the seventh sorted rank as a variable cap in its stress procedure. D39 applies the three-coordinate test immediately on the two rows.

The defect therefore affects the earlier *induction input* in S1, N1, the exact-mass reductions at 36 and 37, then cancellation at 38 and 39 at the same independent slopes. It is not an error in the two D39 K-three tests. Rechecking only those two tests would not repair the induction. Either local argument above discharges the affected S4 case subject to its stated earlier premises. This note does not recertify the other ordinary proofs.
