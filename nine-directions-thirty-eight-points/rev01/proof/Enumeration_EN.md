# Independent reconstruction of the mass-38 arithmetic rows

The independent.py program takes no input for generation. It imports only Python standard-library modules. An optional first argument is a JSON file for comparison, either the ordered rows or an object with a rows key. An optional --write followed by a new path emits compact JSON rows without a trailing newline. Every row encodes \(r,R,S,a\), a signature \((q,e,f,t,g,b)\) and the sorted bit frequencies. Here \(b\) in the signature means **bit slack**, not mass. This is a second implementation of the mathematical conditions of Rev01 §3. It does not use any tables from its generator. The choice of conditions, including the deliberately relaxed five-face representation, is shared.

## Arithmetic

For \(1\le u\le74\), compute \(F_0(u)\) from the lengths of runs of ones in each binary digit. The checked inequality \(2F_0(u)<7u\) covers the signed second moment. Use \(7\le R\le37,\ 9\le S\le R+F_0(R)\). This omits the preliminary sized optimization of Rev01. Check \(T=9R-2S>0\) throughout this larger range. With \(b_{\mathrm{mass}}=38\), require
\[
 T^2\le261R,\qquad \sum_i \max(R-2a_i,0)^2\le W
 =\lfloor (29\cdot38R-T^2)/29\rfloor .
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

Generate ranks from largest to smallest, checking the remaining square budget by the exact part minimum. Keep the omitted basis and two-smallest-rank inequalities of Rev01 §3. Summing the signature counts gives \(1+q+e+f+t+g=R\), so the bit slack is \(3R-2+f+2t+3g-q-S\). Enumerate signatures from largest faces down, with the edge count forced. The upper bounds between successive levels use iterative tables for the same minimum-degree link argument as Rev01. Two distinct five-faces would already require at least \(2\cdot32-16=48\) faces, and any one five-face needs at least five four-faces. This justifies the harmless initial ceiling on \(g\) in signatures. There is no six-face. A largest face of size \(h\) supplies \(h\) frequencies of at least \(2^{h-1}\). Check their excess over the \(h\) largest caps. When \(g=1\) retain the five forced frequencies sixteen and ones elsewhere as in Rev01. Such a row does not assert that all its frequencies are achievable.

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
Both lists are sorted. The order is optimal for this matching by the exchange inequality for two entries. The cap list consists of the first seven ranks in physical rank two, or ranks 1,2,3,5,6,7 in rank three by the five-pencil cap and greedy omission, padded by its largest value. The code packs each coordinate as a run of ones in a separate 64-bit block, so the population count of the bitwise intersection is exactly the sum of minima. No coordinate exceeds 37.

## Scope

The scan produces 200 candidate triples \((r,R,S)\) before the word filter, 86,176 word occurrences before signature filtering, 317 distinct candidate signatures omitting slack, and 112,214 word/signature pairs before constructing the actual graphs or retaining the five-face bound. The final 1,441 rows give 840 distinct records after dropping frequencies, or 596 tags after also dropping the signature. These are necessary-condition records only. The graph calculation neither verifies the derivative arguments nor proves geometric exclusion.

## Replay retaining the public arithmetic

The separate hybrid.py run invokes the fixed public tests/generate.py at 38 twice in memory. A first pass intercepts requests to the faces function and supplies an empty set of ordinary frequencies solely to discover the queried signatures. Five-face placeholders bypass this function. The second pass supplies the fully enumerated responses from face_cache.cpp. All other functions and file contents remain as published, and the pass-by-pass arithmetic stages are compared. The wrapper accepts the Rev01 directory as its first argument and optionally a row JSON for comparison as its second argument. An optional third argument specifies a new path for compact row JSON.

The C++17 program fixes vertices 0,1,2,3 of one four-face if one exists, or 0,1,2 of one triangle if triangles occur without a four-face. Otherwise it fixes no face. A relabeling realizes this choice in every eligible complex. Insert all compulsory subfaces, then enumerate the full remaining edge sets. The wrapper checks their binomial counts. For each graph, a triangle whose maximum vertex lies outside the fixed face is available exactly when the two smaller neighbors of its maximum are linked. Enumerate arbitrary subsets of these triangles of the required size, retaining all compulsory triangles. Test the four subtriangles of each remaining four-set and choose all required subsets of passing four-sets. At each leaf, record the sorted vertex frequencies with singleton incidences. Unlike the public optimization which can fix two four-faces by overlap type, this replay never fixes a second face. The public and replacement frequency sets are also compared directly for every query with no more than 250 seeded graphs, at most seven vertices and at most ten edges.
