# The mass boundary and the earlier planar proofs

## The induction inputs

We use the following statement at the **same nine independent slopes**. No component with disjoint opposite supports and \(9\le b\le36\) exists. The proof is included in the six successive appendices. Page numbers in this table count from the first page of the bound appendix. Each component uses its actual mass per sign.

\begin{center}\small
\begin{tabular}{llrl}
\toprule
Part & References & Pages & Contribution to the nine-row bound\\
\midrule
II & P1--P11 &1--16& maximal lifts, chambers, derivatives, through 32\\
III & E1--E6 &17--24& through 33 and five rows on six copies\\
IV & S1--S9 &25--38& through 34, stress tests and a separate lower side\\
V & N1--N9 &39--52& through 35 and the seven-copy tie test\\
VI & P7.1--P7.12 &53--68& mass 36, reduction to six tags\\
VII & Endpoint at 36 &69--82& moment and layer exclusions in both lift ranks\\
\bottomrule
\end{tabular}
\end{center}

The appendix papers use local section and page numbers. P7 without a decimal denotes the bit bound in Part II. P7.10a records an intermediate step in VI. For specialization and universal obstructions see Sections 9 and 10 of the main paper.

For a layer argument one can retain a connected component of a subcollection of directions. Its physical dimension is at least the dimension they span in the realization at hand. Thus use the bound for a maximum lift of **at least** that rank, as in P2. The needed costs per sign include five for four rows, six for five, fourteen for seven and twenty-one for eight. A nine-row lift of rank at least four costs at least 45. For six rows the stronger cutoff ten follows from P7.2. In its borderline case the second moment could have image dimension sixteen only at equality in every binary split. This would give four independent slope classes with six independent mixed second products and zero squares. An omitted class could then use at most one basis coordinate, contradicting the minimum relation support five. After the moment vanishes, equality in the trace comparison would require an integer entry of \(CC^\top C\) equal to \(45/2\) at a zero of the matching sum \(C\). This cutoff applies also to pencil layers at 37.

## Reconciliation at actual mass 36

N1 first forces \(b=36\) for the last step through 36. P7.8 excludes two five-direction pencils at this even mass. Part VI supplies an arithmetic proof. An additional check uses Sections 3 and 4 at that mass. In the parallel ledger 219 raw rows lead to 47 low records and 26 others tested by the scalar comparison after 146 exclusions. Grouping these 73 records by physical rank, coefficient dimension, rank sum and sorted list gives 40 tags. The order of operations matters when giving intermediate counts.

* First remove the one dimension-twelve tag by the scalar test. The line, pencil and contraction arguments of VI remove 8, 7 and 10 tags, respectively. There are 14 left.
* Of these, six tags in dimensions ten and eleven fail the scalar test. The other eight have \(R=9,\ S=18\). Applying the scalar test first to all 40 would instead leave 33 tags before removing those 25. The file endpoint36.csv gives the two compatible readings.
* In the line and pencil cases use the **even** arguments of P7.7–P7.10. In particular the six-layer cases use the projected cycle, the three-direction graph or the two parallel triples. The twelve-layer argument uses the common-circle analysis and cancellation. A configuration partitioned entirely into pairs is allowed by parity at 36.

For the remaining eight tags let \(l_i=9-2a_i\) and \(G=36I-\mathbf1\mathbf1^\top\) on the nine centered matchings. Section 3 explains the inequalities with actual traces \(t_i\ge l_i\). For the string \(112222224\) one has
\[
  l^\top G^{-1}l=9,\qquad
  t^\top G^{-1}t\le9.
\]
Since \(G^{-1}l>0\) componentwise, expanding about \(l\) forces \(t=l\). Equality of squared projection norm forces the entire cross matrix \(N\) into the centered matching span with coefficients \(G^{-1}l\). Every row is a permutation of those nine entries padded by zeros to length 36, less their common mean. After multiplying by 108 the values and counts are
\[
\begin{array}{c|rrrr}
\text{value}&-5&15&21&3\\
\text{count}&27&6&2&1
\end{array}
\]
by \(G^{-1}=(I+\mathbf1\mathbf1^\top/27)/36\). As \(NN^\top=XX^\top\), the diagonal of \(108XX^\top\) equals the scaled row square sum divided by 108, namely 27. Apply the degree-four moment identity of P7.11 or Section 4 to the square of \(q(s)=(s+5)(s-15)\) on scalar products with a fixed positive row at this scale. Its nonnegative diagonal term alone would give
\[
  147456=q(27)^2\le 2q(21)^2+q(3)^2=57888.
\]
Thus this tag in each physical rank is excluded.

## Why the last six require a separate proof

The three lists \(112222233,122222223,222222222\) each remain in ranks two and three. Part VII proves the sixth-moment identity for these six. In rank three the relation space has dimension \(18-9-9+3=3\). The supported-stress argument there splits according to the rank sum on the five-row pencil. At sum ten the six-vertex graph would need minimum degree four in a simple bipartite graph. At sum eleven the spanning mass-six layer would inject a two-dimensional solution space into a one-dimensional pinned kernel. Rank two has its own normal-vector proof. With one line there are exactly seven planes in this ledger. The eighth-plane issue arises only in Section 8 at 37.

VII also treats the four-layer possibility at 36. It allows a layer of mass twelve together with three of mass eight. A relation among three nonzero decomposable tensors forces their projective factors to agree outside at most one slot, giving an actual common binary direction in the argument there. At 37 the mass partitions and normal degrees are reconsidered. No sign parity argument from the odd case has been used to establish the bound through 36.
