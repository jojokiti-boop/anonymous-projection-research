# Obstructions for every eight-row and nine-row list

A nonzero finitely supported signed integer measure whose image in each row is zero yields a collision. Its positive mass equals its negative mass. The positive and negative parts give the two inputs, counted with multiplicity. We include the lower-side argument here so that the exact interval does not require an upper bound for a different number of rows.

## Seven prescribed directions

Ignore zero rows and proportional repeats, enlarge to the required number of distinct projective rows, and choose coordinates with all first entries nonzero. This is possible by avoiding finitely many lines. Undo the coordinate change on the constructed pair at the end. The normalized rows are \((1,z_i)\) with distinct finite real \(z_i\). For the first seven index by \(0,\ldots,6\).

Use the seven-row construction of Tanzawa [T7, Theorem 0.1], also used in S9 and [T29, Section 19]. Take triples \(i<j<k\) with \((i+1)\mathbin{\mathrm{xor}}(j+1)\mathbin{\mathrm{xor}}(k+1)=0\), where xor is bitwise exclusive or. Let \(G\) range over all relabelled triple systems. There are thirty systems. Each system has a well-defined sign \(\epsilon_G\) equal to the parity sign of any permutation producing it, fifteen of each sign. For a direct finite verification iterate over all \(7!\) permutations, sort the images of the triples internally and then externally, and compare the parity on each equal key. This and the following integer identity are reproduced in the accompanying seven-row test.

Define \(z_f=\prod_{i\in f}z_i\) with complements taken inside the seven labels, and put
\[
 p_G=\left(\sum_{f\in G}z_{f^c},\ \sum_{f\in G}z_f\right),
 \qquad \mu=\sum_G\epsilon_G[p_G].
\]
For a fixed \(i\), the three triples through \(i\) pair the other six labels. Swap the two labels of each pair. This odd permutation keeps those three triples unchanged. Every other triple takes one label of each pair since a pair of labels occurs in a unique triple. Swapping replaces it by its complement among the six. Its contribution to the observation is \(z_i(z_f+z_{\{0,\ldots,6\}\setminus(f\cup\{i\})})\), unchanged. The swaps are an involution on systems because the pairs through \(i\) are unchanged. This proves cancellation in all seven rows.

The polynomial \(\sum_G\epsilon_G (p_G)_2^7\) is alternating under relabelling and homogeneous of degree 21. Each difference \(z_j-z_i\) divides it, so it is a constant times their product. At \(z_i=i\) the ratio is \(-105\) by the finite sum. Thus \(\mu\ne0\) for every distinct tuple, including cases with coincident sites after evaluation. After cancellation its positive mass \(m\) is between 1 and 15.

## Adding rows

Let \(T_u\) translate every site by \(u\). Translation preserves silence on a row. If \(u\ne0\), the difference \(1-T_u\) is injective on finitely supported measures, since a period would produce an infinite orbit of any nonzero atom. It forces silence on every row killing \(u\).

For eight rows choose a sufficiently long vector in the eighth kernel. The original and translated supports are disjoint, so \((1-T_u)\mu\) is nonzero of positive mass \(2m\le30\). Pad with the same points on both sides to 30.

For nine rows choose a positive site \(p\) and negative site \(q\) of the reduced measure matched in the first row. Such a pair exists by silence and \(p\ne q\). The unique decomposition \(p-q=u+v\) along the eighth and ninth kernels has both terms nonzero, because \(p-q\) lies in the distinct first kernel. Then
\[
           (1-T_u)(1-T_v)\mu
           =\mu-T_u\mu-T_v\mu+T_{u+v}\mu
\]
is nonzero and silent on every row. At \(p\) the first and last summands have opposite units. Even if there are further overlaps, at least one unit of each sign cancels. Hence the positive mass is at most \(4m-1\le59\). Add common occurrences to reach 59. Redundant rows discarded at the start add no information. This proves Theorem 2.

These examples are constructed separately for each list. They do not specify a single pair that fails on every list. A smaller collision for a particular nine-row list is consistent with both theorems.
