# Independent reconstruction of the mass-39 arithmetic rows

The degree.py program takes no input for generation. It imports only Python standard-library modules. An optional first argument is a JSON file for comparison, either the ordered rows or an object with a rows key. An optional --write followed by a new path emits compact JSON rows without a trailing newline. Every row encodes \(r,R,S,a\), a signature \((q,e,f,t,g,b)\) and the sorted bit frequencies. Here \(b\) in the signature means **bit slack**, not mass. This is a second implementation of the mathematical conditions of D37 Rev01 §3. It does not use any tables from its generator. The choice of conditions, including the deliberately relaxed five-face representation, is shared.

## Basis deletion and small subsystems

Use the largest-weight physical basis by greedy deletion. Its total weight is at most \(R\), since all its labels are omitted. The two largest ranks can be deleted, and at physical rank three a third is available within the six largest. Indeed six directions cannot be a pencil. In rank three each prefix of size \(m\) has rank at least \(m/3\). By summation by differences this gives \(S\le3R\). The two smallest blocks have sum of dimensions at least \(R+1-19\) since the occupied cosets modulo their sum must span the quotient affinely and each costs at least two per sign.

For \(S<18\) there are at least \(18-S\) matching lines. If there are \(t\) of them of span dimension \(h\), then \(t\le2h-1\) by the restricted planar projection (the two forms up to common scale have at most that many independent parameters), and \(t\le L(h)\). For nine lines require \(h=R,S=9\). Each layer costs at least the ceiling of \((2+t-h)2^{h-2}\), and for \(2\le t\le8\) also the following P11 bounds in order of \(h=2,\ldots,t\).

| Lines | Minimum costs in increasing dimension |
|--:|:--|
| 2 | 2 |
| 3 | 3, 4 |
| 4 | 5, 6, 8 |
| 5 | 6, 9, 12, 16 |
| 6 | 9, 12, 18, 24, 32 |
| 7 | 14, 18, 24, 36, 48, 64 |
| 8 | 21, 24, 36, 48, 72, 96, 128 |

There are at least \(R-h+1\) layers. At most \(g=\min(9-t,L(h)-t)\) other blocks can meet that span. If some are forced transverse, one such has dimension at most \(\lfloor(S-t-2g)/(9-t-g)\rfloor\) by averaging. Modulo it, every class contains at least two layers by injectivity within one layer. This gives the next bound.

## Arithmetic

For \(1\le u\le76\), compute \(F_0(u)\) from the lengths of runs of ones in each binary digit. The checked inequality \(2F_0(u)<7u\) covers the signed second moment. Use \(7\le R\le38,\ 9\le S\le R+F_0(R)\). This omits the preliminary sized optimization of D37 Rev01. Check \(T=9R-2S>0\) throughout this larger range. With \(b_{\mathrm{mass}}=39\), require
\[
 T^2\le270R,\qquad \sum_i \max(R-2a_i,0)^2\le W
 =\lfloor (30\cdot39R-T^2)/30\rfloor .
\]
The least possible square cost for any fixed number of positive parts and fixed sum is computed by splitting off one part and minimizing over all its values. For \(S<18\), small independently scans dimensions of the line span and candidate line counts, comparing the largest affordable number of layers to the spanning and transverse lower bounds using P11. The test with \(h\) dimensions, \(t\) lines, \(g\) further intersections allowed and at most \(Q\) layers is
\[
 (9-t-g)(R-h+1-\lfloor Q/2\rfloor)\le S-t-2g
\]
when a transverse space is forced. This is the transverse averaging test with integer floors cleared.

For \(p=9-r,\ R>p\), impose \(S\le3R\) in rank three. For \(1\le j\le p\) the upper budget for the \(j\) largest active ranks is the largest integer \(h\) allowed by the two groups' minimum square costs and
\[
 j\lfloor (S-h-(7-j))/2\rfloor\ge h .
\]
Indeed the first two greedily omitted ranks dominate each active rank, and the other \(7-j\) entries are positive. Fewer than \(j\) contributing slopes may be covered by padding to \(j\) active ranks.

Use forward dynamic programming, starting with the empty face on zero bits. A state stores bit count, size \(m\) and maximum relaxed credit. To obtain a state with \(k\) bits add a slice of \(i\) sets to a state of \(k-1\) bits. Require \(1\le i\le m,\ ki\le F_0(m+i)\) and \(m+i\le R\). Increase credit by at most \(i+F_0(i)\), then cap it by \(F_0(m+i)\) and the budget at \(\min(k,p)\). These transitions include every complex by removing a least frequent bit: the old slice retains every other singleton, and the link belongs to the old slice. Any subset of actually charged incidences in the old slice satisfies the same budget there because the original omitted directions remain fixed. Credit therefore bounds the assignable distinct slope incidences even if two bits belong to the same slope or some belong to auxiliaries. Require a state of size \(R\) with at least \(p\) bits and credit at least \(S-R\).

Generate ranks from largest to smallest, checking the remaining square budget by the exact part minimum. Keep the omitted basis and two-smallest-rank inequalities of D37 Rev01 §3. Summing the signature counts gives \(1+q+e+f+t+g=R\), so the bit slack is \(3R-2+f+2t+3g-q-S\). Enumerate signatures from largest faces down, with the edge count forced. For clarity let \(M_j(i)\) bound the number of \((j+1)\)-faces when there are \(i\) faces of size \(j\). Put \(M_1(i)=\binom i2\), \(M_j(0)=0\). For \(j\ge2,i>0\), take the least \(v\) with \(\binom vj\ge i\), and maximize \(M_j(i-h)+M_{j-1}(h)\) over \(1\le h,\ hv\le ij\). Indeed a vertex of minimum positive incidence among the \(j\)-faces has such a count \(h\). Delete it, then count its link separately. Two distinct five-faces would already require at least \(2\cdot32-16=48\) faces, and any one five-face needs at least five four-faces. This justifies the harmless initial ceiling on \(g\) in signatures. There is no six-face. A largest face of size \(h\) supplies \(h\) frequencies of at least \(2^{h-1}\). Check their excess over the \(h\) largest caps. When \(g=1\) retain the five forced frequencies sixteen and ones elsewhere as in Rev01. Such a row does not assert that all its frequencies are achievable.

## Independent graph search

For every required pair \(q,e\) with \(g=0\) the search starts with all descending degree lists summing to \(2e\). Let \(f_0,t_0\) be the separate minimum triangle and four-face counts requested at this pair. A degree list \(d\) must satisfy
\[
 \sum_i \binom{d_i}2\ge3 f_0,\qquad
 \sum_i \binom{d_i}3\ge4 t_0.
\]
Moreover, the sum of the largest \(e\) values of \(\min(d_i,d_j)-1\) over possible edges must be at least \(3f_0\), by counting triangular incidences on the edges.

Assign the upper triangle of the adjacency matrix row by row. Among successive unused vertices with the same initial degree and the same incidences on all processed vertices, choose an initial segment as neighbors. This loses no isomorphism class. For a fixed already assigned prefix one may permute these equivalent vertices to realize just such a choice. Later assignments are exhaustive subject to the same rule. This procedure can retain duplicates, so the recorded number of graphs is a search count. A residual degree list is tested by connecting a maximum-degree vertex to vertices of highest remaining degrees and recurring on the reduced list. For necessity, if a chosen neighbor has lower or equal degree than a missed desired vertex, the missed vertex has a neighbor distinct from these three that the chosen neighbor lacks. Swapping the two corresponding edges preserves degrees and makes the desired adjacency. Iteration proves the pruning rule.

For each resulting graph enumerate all allowed subsets of its triangles, and then all allowed subsets of the four-cliques with every triangular face selected. Thus no triangle or pair of tetrahedra has to be fixed before graph generation. Record the sorted per-vertex incidences, counting the singleton itself once. For a frequency list \(x\) and a cap list \(c\) the acceptance criterion is
\[
 \sum_i \min(x_i,c_i)\ \ge\ S-R .
\]
Both lists are sorted. The order is optimal for this matching by the exchange inequality for two entries. The cap list consists of the first seven ranks in physical rank two, or ranks 1,2,3,5,6,7 in rank three by the five-pencil cap and greedy omission, padded by its largest value. For necessity, assign each actual charge of a column to one present bit of its label. Keep one bit per active slope with that slope’s cap. Additional bits can only be helped by using the largest cap, and auxiliary bits can be left uncharged. The code packs each coordinate as a run of ones in a separate 64-bit block, so the population count of the bitwise intersection is exactly the sum of minima. No coordinate exceeds 38.


## Results and separate reconstructions

There are 241 preliminary triples, 127,261 word occurrences, 469 signatures and 224,574 word/signature pairs before the final graph tests. The result has 5,105 distinct rows, 2,896 profiles omitting the frequencies and 1,910 tags omitting also the profile. The five-face relaxation accounts for 666 rows. None is interpreted as an actual incidence complex. These tests are necessary for the selected configuration.

The second route uses D37's arithmetic with only the frequency oracle replaced. In that oracle fix one largest face of size four, or of size three when no four-face is needed, by relabelling. Choose all edges outside the required ones, all subsets of the remaining triangles and all subsets of admissible four-faces at the required cardinalities. Without triangles no face is fixed. The number of tested graphs for a seed of size \(h\) is \(\binom{\binom q2-\binom h2}{e-\binom h2}\). This checks 461 queries and returns 27,870 frequency tuples. The original frequency function is compared directly on 33 small queries.

A third implementation groups equal entries of each rank partition by their multiplicities, uses the parity recurrence for bit weight and propagates the required credit in reverse by testing all possible sizes of the removed link. It shares the C++ graph oracle with the second route. The first route generates the graphs independently. All comparisons are of complete sorted arrays, with no use of any cardinality as a stopping rule. The same tests at 38 recover the supplied array. Separately, the unmodified public D37 generator evaluated at 39, including its own face function, gave a byte-for-byte match on the compact row array (241 stages, 461 distinct graph queries). The four runs share mathematical conditions and some code.
