# The statement and the change of endpoint

**D38 Rev01 · 1 January 2027.** Unrefereed manuscript. The proof uses finite checks and the published D37 Rev01, reproduced unchanged in the accompanying archive.

For a real two-column matrix \(D\), observe a finite unordered list \(X\) in the plane by recording for each row \(d_i\) the multiset of values \(d_ix\), \(x\in X\). Every repetition is counted. The measurement does not pair observations from different rows. Write \(m_2(n)\) for the minimum row count for which one fixed matrix distinguishes all inputs of size \(n\).

**Theorem.** A nonempty Zariski open subset of the real nine-by-two matrices separates all real planar multisets of sizes one through 38 simultaneously. The empty input is immediate. One explicit integer list that works simultaneously is
\[
 (1,0),\ (0,1),\ (1,1),\qquad
 (1,2^{75\cdot38^j})\quad (0\le j\le 5).
\]
In particular \(m_2(38)=9\), and the known interval with minimum nine extends to \(30\le n\le38\).

This statement has different quantifiers from the obstruction at 59. For **each** list of nine rows a different pair may be chosen at size 59. With the result proved below the least size where every nine-row list fails lies in \([39,59]\). Nothing here determines the answer for 39 through 58. No eight-row separation theorem at size 29 is used.

## What first changes

Use the nine algebraically independent slopes of D37 throughout the generic proof. The previous separation through 37 is available at **these same slopes**. Indeed D37 proves this before specialization. Merely having a successful numerical list at the old size would not justify that substitution. Choose matchings on the residual supports after cancellation. Each nonempty component of a new counterexample must have exactly 38 occurrences per sign, so it is the only component and no occurrence was cancelled. The parity of 37 is lost. Pair partitions can now occur arithmetically, for example three pairs of masses \(6,6,7\) per pair representative. All arguments below start at mass 38.

* The physical-rank cutoffs remain strict. The first change in the raw ranks ordered by coefficient dimension occurs already at \((R,S)=(8,15)\). In the word 111111234 the positive-part square sum is 236. The necessary centered Gram bound compares \(42^2=1764\) with \(28(296-236)=1680\) at 37 and \(29(304-236)=1972\) at 38. Both physical ranks gain this word. The first new pair of dimensions and sum is \((10,20)\).
* The fourth-moment scalar test of D37 §3 ceases to exclude \((11,24)\). Using the notation there, \(U>0\) at both sizes, whereas \(U^2-nc^2E\) changes from \(10203853/30052288\) to \(-73622560/79239861\). The same discriminant was already negative at \((10,21)\). At \((12,27)\) it remains positive. The two failures are handled geometrically, with the rank-three part at \((11,24)\) excluded by stresses.
* A five-direction pencil with six occupied layers can now have two layers of seven. The previous field-intersection proof that recovered a single missing displacement by balance no longer suffices as written. L1 uses a three-position obstruction. At coefficient rank nine the mass partitions 8,8,8,14 and 12,12,14 require new tensor arguments. At ranks ten and eleven the isolated eight-copy layer can even have zero fourth tensor and is treated separately.
* In high ranks it is invalid to identify all bits with distinct directions, to continue the 37-point table by index, or to discard every branch involving an auxiliary derivative. The exceptional auxiliary reading at index 1226 and the coupled rank test at 898 are explicit examples.

## Reduction and the finite cover

Take the field \(F\) of real algebraic numbers. Choose nine slopes algebraically independent over \(F\). In the one component choose a matching of occurrences in each report, including arbitrary bijections at ties. Use the physical lift of maximum dimension for this fixed matching pattern as in D37 §1. Translate a point to zero. The span over \(F\) of the lifted sites has dimension \(R\). In coefficient coordinates write \(V=F^R\), \(M\) for the map to the physical space of dimension \(r\), and \(A_i\) for the spans over \(F\) of the actual matched differences. These subspaces span \(V\) by connectivity and intersect pairwise in zero. Let \(a_i=\dim A_i\), sorted when recorded as a word, \(S=\sum a_i\). After scalar extension some vectors can lie in the kernel of \(M\). On algebraic vectors it is injective.

Here and in the following sections a reference to D37 designates the supplied fixed Rev01, including its bound appendices. We use the following mass-independent inputs as previously proved lemmas. The numerical enumeration and all the new exclusions are given in this draft.

1. D37 §2 and its appendix references give cost at least 45 in physical rank at least four, and costs \(4\cdot10,3\cdot14,2\cdot21\) for six, seven or eight directions in a physical pencil in rank three. They all exceed 38. Thus \(r=2,3\) and at most five of the nine directions belong to a pencil in rank three.
2. In a generic plane projection use \(P(t)=A+tB\) and nodes \(z_i\) with \(P(z_i)|_{A_i}=0\), retaining independence over \(F\). Use the derivative construction of D37 §3, with partials at fixed \(t\) and other transcendence variables called auxiliary. For every algebraic \(u\)-space with intersections \(b_i\), selected derivatives give a lower ideal of size \(u\) and
\[
 \sum_i b_i-u\le\sum_i\min(b_i,e_i),
\]
where \(e_i\) counts selected derivatives involving slope \(i\). Binary encoding gives total incidence at most \(F_0(u)=\sum_{j<u}\operatorname{popcount}(j)\). The load bound \(u+F_0(u)\) extends to real subspaces by real closed field transfer. In dimension four with at least five hits the sharper cap is seven by D37 §7. For this sharper statement omit the two largest intersections first. Weight four above dimension requires a full binary square and two distinct nonomitted slopes each charging twice. Together with the two omitted, four intersections would cost two each, leaving nothing for the fifth.
3. On \(V\) the first slope classes modulo the initial and auxiliary classes have dimension \(9-r\), with the relations of D37 §3. Any physical basis may be omitted. Auxiliary first classes have priority. A maximum-weight basis omits the two largest ranks and in rank three another among the six largest. The binary caps below follow. The signed first moment vanishes by disjoint blocks. The signed second moment vanishes because its nonzero image of dimension \(u\le74\) would require intersections of dimension at least \(u/2\) in all nine blocks, contradicting \(2F_0(u)<7u\). Hence whitening gives \(R<38\) and the two centered trace inequalities in the enumeration chapter. The proof of these inequalities in D37 §3 applies at the actual mass. The arithmetic check includes positivity of \(9R-2S\).
4. For the two smallest blocks, distinct occupied cosets of their sum cost at least two occurrences per sign, giving \(a_1+a_2\ge R+1-19\). The rank-one chamber, transverse-class and physical basis bounds of D37 §3 use only this new mass and the published small-order inputs. The enumeration chapter details an independent implementation. No conclusion from the old list of surviving tags is needed. The load and derivative estimates are used for one configuration throughout.

A raw record consists of \((r,R,S,a)\), five binary face counts and the bit slack, and sorted frequencies or the specified five-face lower bounds. The original generator at 38, a separate Python search in descending degree order and a C++ graph search with the public arithmetic give identical ordered arrays. The 533 records at 37 are all present, with 908 additions. The 1,441 records give 840 distinct records after frequencies are forgotten and 596 tags after the binary profile is forgotten. Sixty entries use the relaxed five-face rule. Binary profiles need only be necessary, and no recorded tuple is presumed realizable.

## Reading the proof and the ledger

The final ledger partitions the 1,441 indices as follows. Counts are of indices, with the final test after referrals. For compactness, the letters N and F refer to the dimension-nine and fifth-moment chapters. The direct low-rank arguments cover all records of their indicated shape, independent of binary readings.

| Final argument | Indices | Location |
|:--|--:|:--|
| L3 lines and L4 pencil | 61 + 2 | Low ranks |
| N19 contraction and N6 sixth moment | 13 + 28 | Dimension nine |
| F10 and F11 fifth moment | 64 + 32 | Six layers |
| Fourth moment and scalar signs | 79 + 74 | Codimension at most four or five |
| Rank-three merging, stress, paired ranks | 127 + 681 + 1 | Stress loads |
| Short cubic and one-partition test | 13 + 1 | Stress chapter, rank two |
| C1 and C2 | 66 + 30 | One or two cubic increments |
| High-order rank-two cases | 169 | Dense ranks |

In the stress subledger 1,016 indices give 1,026 readings, including 56 referrals at \((10,21)\). The dense subledger adds one double reading at 292. The combined count is 1,452, treating a universal exit or a failed merger search as one reading. This counts distinct decision cases. It is not a count of named permutations or every possible bit assignment. A complete map from zero-based indices to final arguments is in the attached data. A label in a word may be permuted only along with its attached space and matching.

Two checks isolate the endpoint issues. At \((R,S)=(11,24)\) the 109 records give 110 readings. In physical rank two all 32 use F11. In rank three, seven fail the merger test and 70 give 71 stress readings, with index 644 split. We do not use the fifth-moment argument on those rank-three rows. The 74 records needing an upper bound of five on the first-order codimension split into 54 at \((r,R,S)=(3,12,27)\) and 20 at \((2,13,30)\). Their actual codimension may be smaller.

The following chapters prove these exits. L1 is needed for N19. The stress computation itself uses a weaker skew bound to avoid depending on L1. The final chapter gives specialization, comparisons and the verification limits.
