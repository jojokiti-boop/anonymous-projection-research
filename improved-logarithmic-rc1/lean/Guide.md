# Sharp logarithmic bound: Lean verification

## Scope

Write $k=d+1$, with $d\ge0$. A point is a function from the first $k$ indices to the reals. Row $a$ applied to $x$ is $\sum_{j=0}^d t_a^j x_j$. Nodes are distinct positive integers chosen before the inputs. All names below are in the namespace **Erasure**. The complete Lean types, definitions of the measurement operations, axiom reports and replay results are in **kernel.log**.

| Lean theorem | Claim verified |
|---|---|
| graded_partial | For a finite nonempty vertex set with $N$ labels and polynomial constraints at distinct nodes over any infinite field, edge mobility at degree $d$ and at least $D$ active colours per vertex imply $2^D\le N^k$. |
| strict_partial | Under the same assumptions, $D>0$ and a degree-$d$ polynomial realization distinguishing the endpoints of every edge imply $2^D<N^k$. |
| isolating_frame | For each $m,N,d$ a single list of $m$ nodes works for all $D>0$ with $N^k\le2^D$. Every nonempty set of at most $N$ distinct points contains a point with another point in the same bin on fewer than $D$ rows. |
| graded_literal, graded_log_count | For $m>0$ and $(2n)^k\le2^m$, one list separates all real multisets of size $n$, including repetitions. For $n>0$ this works at $m=\lceil\log_2((2n)^k)\rceil=\lceil k\log_2(2n)\rceil$. |
| signed_log_count, universal_unique | The same count suffices for arbitrary signed real atomic measures with at most $n$ support points. The second theorem chooses nodes before quantifying over **all** abelian coefficient groups in a given universe. |
| weighted_literal | If $D>0$ and $(2n)^k\le2^D$, the selected list separates such weighted measures even if only an arbitrary subset of at least $D$ of its $m$ rows is retained. |

The positive integer bound in **boxWidth** gives $t_a\le m(1+d(N^N)^m m N^2)$, with $N=2n$ for separation. This is a large finite existence bound. The code proves neither an efficient way to search this grid nor a bit-complexity or conditioning guarantee. Theorems refer to exact data, with the stated erasure guarantee. Real scalar multisets carry multiplicity and no labels. In the weighted model a finitely supported function assigns the total weight at each distinct location. The pushforward **Finsupp.mapDomain** sums weights across all coincident points and drops zeros. Cancellation, torsion and a change of sign require no exceptional cases.

## A discrete proof of the exponent and strictness

This proof bypasses characteristic curves and numerical quadrature. It reaches the finite bound including the equality endpoint. It does not formalize the stronger Kraft inequality in the paper, genericity on open sets, or transfer to arbitrary ambient directions. The proof makes no use of any of those assertions.

### 1. Graded losses

At distinct nodes $s_a$ put directed equality constraints on polynomial tuples. A colour is active for a vertex if it has an outgoing edge there. Let $W_q$ be the dimension of all feasible tuples of degree at most $q$, and use $W_q^{+a}$ when colour $a$ is dropped. Set $W_{-1}=0$. Write $h_q$ for the rank of evaluation away from all nodes and $c_{a,q}$ for the rank at $s_a$. Division of tuples by the common linear factor at an evaluation point shows
\[
 h_q=W_q-W_{q-1},\qquad
 \ell_{a,q}=h_q-c_{a,q}= W_{q-1}^{+a}-W_{q-1}.
\]
The second identity at degree zero follows from constancy. The first proves off-node independence of $h_q$.

The budget is
\[
 L_q=q h_q-\sum_{j<q}h_j.
\]
**FilterRanks** gives a determinant-free proof that $\sum_a\ell_{a,q}\le L_q$. For $q>0$, in degree $q-1$ allow a subset of the colours to be omitted, but require the evaluation at every off-node to belong to the degree-$q$ all-colour image. Omitting just one colour meets this requirement by multiplication by its linear factor and rescaling. Each further omission adds at least the single-omission dimension gain, since a tuple satisfying all but that one colour and also the constraints from the previous stage satisfies all colours. On the other hand $q$ distinct off-node evaluations determine such a tuple by interpolation, giving total dimension at most $qh_q$. Subtract $W_{q-1}$ to get the bound.

Mobility means that for each directed edge at $a$ there exists a degree-$d$ tuple respecting all other rows but separating those endpoints at $s_a$. Over an infinite field one can avoid all edge-equality hyperplanes for that row simultaneously. Multiplication by this tuple gives a complementary summand after deletion. Its contribution is at least the rank $v_{a,q}$ of evaluating the old degree-$q$ space at $s_a$ and observing only the active vertices there. In particular
\[
 v_{a,q}\le \ell_{a,q+d+1}.
\]
This follows from **gain_partial**, **added_rank** and **delta_eq**. Kernel inclusion is needed when converting an evaluation gain to a tuple-dimension gain.

### 2. Different active subsets at different nodes

**Pivot** uses a second argument. For each fixed $q$, lift an off-node basis adapted to the flag of images of degrees $0,\ldots,q$. Its total column degree is at most $L_q$. Choose $h_q$ common coordinate rows giving a nonsingular square matrix there. Its determinant is nonzero and has degree at most $L_q$. The sum of nullities of this minor at the nodes is at most $L_q$ by root multiplicities. For every node its number of active selected rows is at most $v_{a,q}$ plus the nullity of this specialized minor. This keeps track of a possible rank drop after the coordinate restriction. Summing, when each vertex is active on at least $D$ rows, gives
\[
 D h_q\le L_q+\sum_a v_{a,q}\le L_q+L_{q+k}.
\]
The selected coordinates are common for a fixed degree, with no requirement of simultaneous nonsingularity at the nodes.

### 3. Binomial comparison and tensor powers

Suppose first $D=bk$. Put $H_j=h_{jk}$. By monotonicity the sum of $h_i$ over $0\le i<jk$ is at least $k\sum_{a<j}H_a$. The last recurrence gives
\[
 (j+1) H_{j+1}+j H_j\ \ge\
 b H_j+\sum_{a\le j}H_a+\sum_{a<j}H_a .
\]
The partial sums $P_j=\sum_{a\le j}\binom ba$ satisfy equality for $j<b$. Move $jH_j$ to the right. All remaining coefficients are nonnegative for this range. Hence $H_0\ge1$ implies $H_j\ge P_j$ inductively and $N\ge H_b\ge2^b$.

A realizing tuple with two different coordinate polynomials gives $h_d\ge2$ by evaluation at a suitable off-node. Consequently $\sum_{a<k}h_a>k$, making $H_1>P_1$ when $b>0$. The coefficient $b-j$ is positive at every subsequent step up to $b$, preserving strictness. These arguments use only natural numbers.

For arbitrary $D$ take $k$ copies of the vertices in a Cartesian product. Give each coordinate its own translated copy of the nodes, all disjoint. A row acts by edges in that coordinate only, fixing every other coordinate. Translate the polynomial variable oppositely in each witness used for mobility. Every new vertex is active on at least $kD$ rows and the new vertex count is $N^k$. For strictness a single lifted nonconstant realizing tuple from one coordinate is enough, since the other coordinates leave it unchanged. Applying the divisible case proves $N^k\ge2^D$, strictly under the additional hypotheses in **strict_partial**.

### 4. From abstract rows to fixed positive integers

**Grid** chooses nodes simultaneously for all arrow patterns with at most one outgoing edge per vertex per colour. A fixed point of an arrow function encodes no edge. After all other nodes are fixed, any feasible nonzero edge difference of degree at most $d$ has at most $d$ roots. A counting argument on disjoint integer grids therefore enforces mobility whenever such a witness exists. For an arbitrary observed point set use one arrow to a different point in each crowded bin, repeating labels if necessary to fill $N$ slots. The coefficient polynomials themselves witness the pattern. Strictness proves **isolating_frame**. In **Clouds**, common occurrences of multiset inputs can be removed. In **Weighted**, apply isolation to the support of the difference of two measures. A singleton bin on any retained row has nonzero weight. This step also explains why erasures may be chosen adversarially.

## Reproduction and provenance

Use Lean 4.24.0, commit **797c613eb9b6d4ec95db23e3e00af9ac6657f24b**, and a built Mathlib checkout with its dependencies at the RC1 pin **f897ebcf72cd16f89ab4577d0c826cd14afaafc7**. The local run used the supplied prebuilt dependency tree. The script checks the Lean version and relies on the supplied Mathlib installation for dependency provenance.

~~~bash
MATHLIB_ROOT=/absolute/path/to/mathlib bash run.sh > my-check.log 2>&1
tail -n 5 my-check.log
~~~

The run copies Lean sources into a fresh temporary directory, builds with warnings treated as errors, prints statements and dependencies through **Scope.lean**, then replays the project declarations over a dependency-only environment using **Recheck.lean**. This driver adapts the RC1 replay tool from earlier public proof work. It rejects unsafe, partial, axiom and directly placeholder-dependent declarations in proof modules. The trust base includes Lean's kernel and the dependency installation. This is a same-kernel replay. The tool drivers are outside the project declarations under replay. Statement.lean additionally checks the direct nonzero-real-direction statement using the verified count theorem, outside the 13 replayed proof modules.

**Core**, **Ranks** and their imports were adapted from the earlier public proof. **Grid**, **Clouds**, **Loss** and **Gain** retain earlier proof arguments. The other proof modules implement the discrete improved-bound proof above. No compiled project modules from previous stages are required. All displayed theorem dependencies use only the standard axioms propext, Classical.choice and Quot.sound.
