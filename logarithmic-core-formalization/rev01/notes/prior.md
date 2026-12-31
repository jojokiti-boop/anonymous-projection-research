# What the two list-recovery papers give at finite length

Independent comparison note, 31 December 2026. The arguments labelled deductions and counterexample below are supplied here. They are ordinary mathematical arguments. No computational check in this note certifies the literature review or the general proofs.

## References and version control

- **A**. J. Brakensiek, Y. Chen, M. Dhar and Z. Zhang, [Combinatorial Bounds for List Recovery via Discrete Brascamp–Lieb Inequalities](https://arxiv.org/abs/2510.13775v2), v2, 11 October 2026. See Theorems 1.6, 1.8, 2.5, Proposition 2.9, Theorem 3.1, Corollary 3.2, and the proof of Theorem 4.1.
- **B**. Same authors, [From Random to Explicit via Subspace Designs With Applications to Local Properties and Matroids](https://arxiv.org/abs/2510.13777v1), v1, 15 October 2025. See §2.1, equation (1), Theorems 2.4, 3.1, 4.1, 4.2 and 6.1, Claim 3.2 and Corollary 4.3.
- **LMS**. M. Levi, J. Mosheiff and N. Shagrithaya, [Random Reed-Solomon Codes and Random Linear Codes are Locally Equivalent](https://arxiv.org/abs/2406.02238v7), v7, 14 November 2025. See Proposition 4.3, equations (11)–(14), Theorem 4.4 and its proof, also Corollary 3.11. This checks the theorem quoted in B at its source.
- **F6**. [Fixed TeX source](https://github.com/jojokiti-boop/anonymous-projection-research/blob/67e1d3dd52ada554604ada478a36f31ac9425f93/corrections/F6-Literature-20261230/paper/Logarithmic.tex), §§1–5. Here the number of rows is $m$, the dimension is $k$, and $N$ is the number of distinct residual atoms. In A and B the block length is often called $n$. Write $K$ for a folded code's message dimension, $s$ for its block width and $R=K/(sm)$ for its rate. Logs below have base two.

## 1. What to credit

The zero-error entropy calculation behind the exponent is already in A. After cancellation, distinct messages with a partner on every row have at most $\lfloor N/2\rfloor$ symbols on each row. A list-recovery obstruction thus has input-list size $\ell=\lfloor N/2\rfloor$ and target output size $L=N-1$. One must repeat this argument for each residual size, since using $\ell=n$ and $L=2n-1$ once would miss smaller obstructions. The conversion exploits just the symbol counts.

In the meaningful range $s\ge L$, A, Theorem 3.1, uses
$$
\frac{K-1}{m(s-L+1)} < 1-\frac{\log \ell}{\log(L+1)} .
$$
This is a finite theorem under its design hypotheses. The proof bounds the dimension of the translated list span by $L$ and applies Proposition 2.9 on that span. Use the proposition where its denominator is positive. The display is inapplicable as written to $\ell=1$. That case follows directly for injective encoders. For scalar rows, $s=1$ cannot accommodate a general span of dimension $L$. For even $N$ the right side is $1/\log N$. Substituting $K=ks$ and $m=k\log N$ would require $1>k(L-1)$, which fails for $L\ge2$. The tighter design estimate in B, Theorem 6.1 replaces the numerator for test dimension $a$ by $K-a$. At equality, since $ak$ is integral, even after the floor the strict test would require $a>k(a-1)$, already false for $k,a\ge2$. A narrow equality at $a=k=2$ gives no strict entropy contradiction. This computation concerns those sufficient estimates.

**Domain check for the displayed inequality in A, Theorem 3.1.** In v2 the display alone can be misleading if a negative denominator is admitted. Take the injective encoder $(x,y)\mapsto(x,y,x+y)$ over $\mathbb F_5$, with $K=2,m=3,s=1,\ell=L=3$. The three kernels are distinct lines. In the tested dimensions 0 and 1 the design bounds are 0 and 1 and hold. The left side of (8) read literally is $-1/3$, strictly below $1-\log_2(3)/2$. Nevertheless the four inputs in $\{0,1\}^2$ yield four distinct codewords inside lists of sizes 2, 2 and 3. Their translated span has dimension 2, exceeding $s$. Proposition 2.9 explicitly requires dimension at most $s$. Requiring $s\ge L$ in this use, or proving a sufficient bound directly on a smaller tested span with positive denominators, prevents this problem. This qualification concerns a literal out-of-range reading. It does not affect the large-width conclusion of Corollary 3.2. A separate issue in Proposition 2.9 is that its rearrangement by division requires $m-(K-1)/(s-\dim V+1)>0$. This follows from the strict test in the positive-denominator regime used above.

A, Corollary 3.2, allows slack and takes large parameters. A, Theorem 2.5 and B, Corollary 4.3, include a rate debit $(L^2+2L+2)/m+\varepsilon$. The displayed hypotheses of the latter use $\rho\in(0,1)$ and sufficiently large length. Direct substitution of zero error at a fixed finite length requires care. B, Theorem 3.1 points from profile thresholds to folded designs, with slack. Its converse transfer in Theorem 4.2 compares against all suitable designs, losing $(b^2+1)/m$ for profile width $b$. Repetition scales the potential, yet its proof returns to the original scalar length where the loss remains. Taking $s$ or the field size to infinity cannot remove it. Likewise LMS, Corollary 3.11, has explicit rate losses when moving to scalar Reed–Solomon codes. These points motivate going directly to profiles.

## 2. Direct profile deduction with no zero-radius convention

Fix $m$ partitions of $N\ge2$ labels, with $\ell_i$ blocks on row $i$. Over $\mathbb F_q$ let $V_i\subseteq\mathbb F_q^N$ be the subspace of vectors constant on those blocks. Put
$$
\eta=1-\frac{\sum_i\log\ell_i}{m\log N}.
$$
For any subspace $U$ whose coordinate evaluations are pairwise distinct, take $X$ uniform on those $N$ evaluations in $U^*$. Let $p_i:U^*\to(U\cap V_i)^*$ be restriction. Then $H(X)=\log N$ and $H(p_iX)\le\log\ell_i$. If $W\subsetneq U$, write $h=\dim U-\dim W$, and set
$$
c_i=\dim(U\cap V_i)-\dim(W\cap V_i),\qquad e_i=h-c_i.
$$
Restriction on the annihilator $S=W^\perp\subseteq U^*$ has image dimension $c_i$ because it consists of the functionals on $U\cap V_i$ that vanish on $W\cap V_i$. Every nonzero $S$ arises this way. There exists a $W$ for which $\sum_i e_i\ge m\eta h$. Indeed, otherwise the minimum of $\sum_i\dim p_i(S)/\dim S$ over nonzero $S$ would exceed $m(1-\eta)$. This minimum is positive in that case. Applying A, Theorem 1.8, with all weights equal to its reciprocal contradicts the two entropy bounds.

In B's notation $\Phi(U,R)-\Phi(W,R)=Rm h-\sum_i e_i$, suppressing the fixed profile from the notation. Consequently $R_{\mathcal V}\ge\eta$ over **every** finite field. This gives the exponent without any rate loss so far. For a nonsingleton profile, $\eta\ge1/\log N$. B, Theorem 2.4(2), equivalently LMS, Theorem 4.4, now bounds the probability of containing this fixed profile by
$$
q^{k-m\eta+N^2}\qquad(k/m<\eta).
$$
There are only finitely many profiles at fixed $m,N$, independently of $q$. Thus the black-box probability bound with this entropy calculation suffices for unrestricted generic scalar rows if
$$
m>(k+N^2)\log N .
$$
The constants here refer to this particular deduction. A smaller loss is derived below.

For clarity, LMS uses a random parity check. As primes tend to infinity at fixed dimensions, its kernel has dimension $k$ with probability tending to one and is then a uniform $k$-plane. The image of an independent uniform $m\times k$ generator has the same conditional law, with full column rank also tending to probability one. A symbolic characteristic-zero realization by distinct messages would remain a realization on a nonempty open set after clearing a common denominator. Its nonzero integer polynomial tests remain nonzero modulo all sufficiently large primes. At fixed degrees their simultaneous success probability tends to one by the elementary polynomial root bound. This contradicts avoidance with probability tending to one. The finite linear-system minor argument then gives an open set of real rows avoiding the profile. This transfer uses independent unrestricted matrix entries. It does not imply avoidance on the moment curve.

## 3. Sharpening the finite comparison by recounting

Here is a refinement of the count in the proof of LMS, Theorem 4.4. It is an independent deduction, not the stated bound of that theorem. For $k\ge2$ set
$$
G=\max\left(\{0\}\cup\{r(N-1-r):2\le r\le\min(k,N-1)\}\right).
$$
For a fixed profile the two conditions
$$
m\eta\ge k,\qquad 2(m\eta-k)>G-1
$$
suffice for generic scalar avoidance.

Translate the last message to zero and let $U$ be the row space of the resulting $k\times N$ message matrix, of rank $r$. It lies in the coordinate hyperplane $x_N=0$ and its coordinate evaluations are distinct. Choose a single $W$ from §2 for each possible $U$. The projected message map $Y:\mathbb F_q^k\to U/W$ is surjective. Each independent random row, regarded as a vector in $\mathbb F_q^k$, must be sent into the image of $U\cap V_i$ in $U/W$, a subspace of codimension $e_i$. For fixed $Y$ the probability is $q^{-\sum_i e_i}$.

For $h=1$ at least $k$ rows are killed by one nonzero functional. At fixed $m,k$ this is absent with probability tending to one, simultaneously for all $U,W$, since every $k$ rows are then independent. For $h\ge2$, proportional maps give identical tests. There are at most $q^{kh}/(q-1)$ projective choices of $Y$. At each $r$ there are at most $\binom{N-1}{r}q^{r(N-1-r)}$ possible $U$ by choosing pivot columns. Since $\sum_i e_i-kh\ge h(m\eta-k)>G-1$ is an integer, it is at least $G$. The union bound is therefore $O_{m,k,N}(q^{-1})$, as required. In particular one can take $N=2n$ in the two sufficient inequalities using $\eta\ge1/\log N$, since $G$ is nondecreasing with $N$. When $G=0$ this count even handles equality. No equality conclusion follows uniformly for larger $G$.

| Dimension $k$ | Input $n$ | §2 probability bound | §3 recount | F6 |
|---:|---:|---:|---:|---:|
| 2 | 2 | 37 | 6 | 4 |
| 2 | 4 | 199 | 20 | 6 |
| 2 | 8 | 1033 | 59 | 8 |
| 3 | 5 | 343 | 39 | 10 |
| 8 | 16 | 5161 | 498 | 40 |
| 128 | 8 | 1537 | 623 | 512 |

These are sufficient row counts for the named methods only. Simpler existing special-case or linear estimates may be smaller. The integer checks in `prior_check.py` use bit lengths, including strict inequalities at exact powers of two.

## 4. Why taking the scalar transfer loss to zero fails in general

**Counterexample to a proposed extrapolation.** The implication “$k/m<R_{\mathcal V}$ forces a generic scalar code to avoid a fixed finite partition profile” is false, even for profiles arising from balanced pairs of disjoint multisets with no singleton on any row. The strict inequality on the rate side is deliberate. This example also defeats a uniform zero-error scalar list-size extrapolation. It respects both cited papers and F6.

Take $k=2,m=5$. By an invertible change of message coordinates and individual nonzero row scalings, normalize the five generic forms to
$$
x,\quad y,\quad x+y,\quad x+s y,\quad x+t y,
$$
where $s,t$ are algebraically independent. The first two forms are a basis. Absorb the nonzero coefficients of the third into that basis, and divide each of the last two forms by its new first coefficient. The last two ratios vary freely. The same normalization works for five independent moment parameters by projective change on the line.

Let the monomial supports for $x,y$ respectively be
$$
P=(s,t,st,s^2,s^2t),\qquad Q=(1,s,t,s^2,st).
$$
Form the grid $B$ of all such polynomial pairs with ten independent integer coefficients in $[0,M-1]$, $M=2^{16}$. Add to every grid point all binary sums of $M g_j$, where in the order of the rows
$$
g_1=(0,s^2),\quad g_2=(s^2t,0),\quad g_3=(-st,st),\quad
g_4=(-s,1),\quad g_5=(-t,1).
$$
Each $g_j$ belongs to the specified coefficient space and is killed by the corresponding row. These five vectors are independent **over the rationals** in that ten-dimensional space, as seen in their separate coefficient positions. Equality of two resulting points implies equality of coefficient vectors, hence equality of the grid parts by reduction modulo $M$, and then equality of the bits. There are $N=32M^{10}=2^{165}$ distinct points. Even and odd bit parity split the set into equal halves with identical row multisets by flipping the corresponding bit. This gives a genuine profile whose points are all active.

For the grid alone each of the first two forms has $M^5$ values. For $x+a y$, the three overlap counts $|P\cap aQ|$ at $a=1,s,t$ are $4,4,3$. An overlap has $2M-1$ possible coefficients and every other position has $M$. Each projection of the added cube has at most $16$ values. Thus the product of the five final projection sizes satisfies
$$
\prod_i \ell_i\le B_*:=16^5M^{18}(2M-1)^{11}
<2^{31}M^{29}=N^3 .
$$
By §2, $R_{\mathcal V}\ge\eta>2/5$ for the resulting symbolic partition profile over every finite field. Yet the construction realizes it on generic real rows. By the polynomial argument of §2 it also exists with probability tending to one over growing primes. The fixed profile is enormous, so the finite error term in B is entirely consistent with this fact.

One can make every input list obey the **same** cap. Apply the construction five times, cyclically permuting the actual rows before normalization and pulling each set back to the original message coordinates. Take sums of one point per copy with five independent scalar coefficients. Distinct choices give distinct sums, since any nonzero vector difference in one summand has a nonzero coefficient in a formal linear polynomial. Equivalently, avoid the finite union of bad scalar choices. The resulting $N'=N^5$ points have at most $B_*$ values on each row, since every row plays each role once. The parity matching in the first copy still works. Taking $\ell=B_*$, $L=N'-1$ yields
$$
2/5 < 1-\log\ell/\log(L+1)
$$
while the generic scalar code fails $(0,\ell,L)$ list recovery. For transfer to large primes one may fix integer scalar coefficients by finite avoidance in characteristic zero first. This is a counterexample to an unconditional finite scalar version of the zero-error entropy threshold. The ratio $N'/\ell$ here is very large. The F6 result concerns the specific row count for the existence of partners and gives no prohibition at $m=5$ for so many labels.

## 5. Scope of the conclusion

A supplies the central entropy exponent under a genuine linear rank condition. B and LMS supply finite probability and asymptotic transfer results. Profile duality makes the overlap with F6 substantial and gives a coarse finite scalar bound. The example proves a genuine failure of a tempting lossless transfer even below the profile threshold. It leaves open possible arguments that use the specific finite relation $m\ge k\log N$ to overcome that failure. For example, repeating each coordinate of a witness forces equal rows and loses independence. A Cartesian product on disjoint generic row lists with the same ambient dimension grows the number of labels to $N^a$ at length $am$, so the profile-width loss in §2 grows rather than disappearing. One cannot infer the F6 equality case by taking either limit.

The cited results thus do not yield the claimed finite count by those substitutions. The fixed source's moving shifts, strict local incidence sum, and special-to-general transfer warrant separate proof. No exhaustive novelty or priority claim is made.

## 6. Reproduction and controls

Run `python3 controls/replay.py` in the archive root. It compares the output of `controls/prior_check.py` with `certificates/prior_check.json`. The script uses only Python's standard library. It certifies the exponents, overlaps, five exact polynomial identities, generator independence, integer product inequality and integer row counts. Its four negative controls alter the product margin, rank, kernel assignment and support. For a small separate case $M=2,s=64,t=64^4$ it enumerates all 32,768 points and checks every projected signed multiplicity. The small enumeration tests the matching and the cardinality bound only. The strict product comparison is certified arithmetically at $M=65536$, without enumerating that grid.
