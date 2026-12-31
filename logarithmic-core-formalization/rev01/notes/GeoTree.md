# From moment systems to unrestricted real rows

The main source is `GeoTree.lean` in namespace `F6.Geo`. Its arithmetic inputs come from `Lift.lean`. The symbolic substitution and finite-family specialization used here come from `Deletion.lean`. All incidence counts refer to distinct row indices, regardless of the number of partners at a row.

## Quantifiers

Let $k\ge 2$, and fix the number of rows $m$ and a maximum support size $N$. Write
$$
g_h(w)=\sum_{0\le j<h}w^j,\qquad 0\le q\le1,\quad 0\le w\le q^{k-1}.
$$
The often useful specialization $w=a^{k-1}$ allows $a$ strictly smaller than $q$.

The local hypothesis concerns finite sets $U$ of pairwise distinct polynomials in one variable, of degree at most $k-1$, with $2\le |U|\le N$. At a node list $s$, write $D_U(p)$ for the number of rows where $p$ shares its value with a different member of $U$. The required strict local inequality is
$$
g_{|U|}(w)<\sum_{p\in U}q^{D_U(p)}.
$$
The proof of deformation transfer uses distinct nodes. The entrance from generic real directions asks for the local theorem at algebraically independent nodes over the reals in a symbolic coefficient field. The set $U$ can depend on those nodes. No uniformity over arbitrary lists of distinct nodes is assumed.

## Coefficient fibers

A label has $k$ coordinates in $F[\epsilon]$. The observation is the polynomial
$$
\sum_{j<k}(s_i^j+\epsilon z_{ij})x_j(\epsilon).
$$
The coefficient vector of order $r$ is encoded as a new polynomial $P_{x,r}(T)$ by `headPoly`. The two polynomial variables occur in different operations. Theorems `head_degree`, `head_coeff` and `leading_match` establish the degree cap, faithfulness, and the actual coefficient comparison. For $r=0$ the perturbation contributes zero. For $r>0$ equality of all earlier coefficient vectors cancels the perturbation at order $r-1$. This last condition matters.

For a nonsingleton finite set $S$, `first_exists` takes the least order $r$ for which the set $U$ of coefficient polynomials has at least two elements. Thus previous unary levels require no extra hypotheses. Every fiber $S_p$ with $p\in U$ is nonempty and strictly smaller than $S$. By `charge_subset`, each incident row at a label in $S_p$ belongs either to its own incident rows inside that fiber or to the incident rows of $p$ among the siblings. These two sets can overlap. The cardinality bound uses a union inequality, so repeated charges are legitimate.

At most $k-1$ distinct nodes can annihilate a nonzero polynomial difference. The proof `pair_cap` maps the matching indices injectively into the roots of that difference. The theorem `sibling_cap` takes the union over $|U|-1$ possible partners. In particular $q^{D_U(p)}\ge w^{|U|-1}$.

Theorem `split_gap` combines the incidence cover, the exact decomposition of the sum into fibers, and `F6.Lift.split_with_excess`. Given the weak bound in every child, it proves
$$
\sum_{x\in S}q^{D_S(x)}-g_{|S|}(w)
\ \ge\ \sum_{p\in U}q^{D_U(p)}-g_{|U|}(w).
$$
Finite-set strong induction gives `lift_weak`. The strict result `lift_strict` uses just the strict excess of the first nontrivial split on top of those weak child bounds. This handles ties, arbitrary finite split depths and singleton children. No abstract tree or path-charge data are supplied by the caller.

## Clearing fractions and specializing

A ring homomorphism from a field into a fraction field is injective. For a substitution carrying the source entries into the deformed rows, `clear_common` clears all denominators of all labels at once. Its nonzero multiplier preserves both distinctness and every row equality in both directions. It gives exact equality of the mass for every base $q$.

The symbolic rows are independent variables over the reals. The nodes may be taken from the first column. The affine substitution joins their moment rows to the entire symbolic array at $\epsilon=1$. That endpoint recovers the original variables even though the nodes depend on them. Injectivity therefore follows by evaluation at one, without assuming independence of the perturbations from the nodes. After clearing denominators, the preceding polynomial result applies directly.

Finite-family specialization preserves the required matches and vector distinctions. Additional matches on the symbolic side can only reduce the mass because $q\le1$. Taking the product of the exceptional polynomials over the finitely many cardinalities gives a single nonzero polynomial. Its nonvanishing set meets every product of infinite real coordinate sets. All bounds hold for every eligible input on that common set.

## One numerical endpoint and multiset cancellation

Using the largest support size suffices for the variable-base result. The theorem `prefix_average` proves that $bc\le g_b(w)$ implies $ac\le g_a(w)$ for $1\le a\le b$ and $0\le w\le 1$. If the conclusion failed, $a w^a\le g_a(w)<a c$ would give $w^a<c$. Every subsequent summand would also be smaller than $c$, contradicting the bound at $b$.

An all-active set $S$ of size $h$ would have mass $h q^m$. Thus `variable_separates` needs only $(2n)q^m\le g_{2n}(w)$ along with the transferred strict inequality. For the original dyadic case `generic_separates` instead uses the natural-number comparison $(2n)^k\le 2^m$. Both include equality.

The theorem `separate` handles multisets directly. If both sides contain the same label, remove one occurrence from each and use injectivity of adjoining a fixed occurrence in each projected multiset. Otherwise the two supports are disjoint. For positive remaining cardinality their union has size at least two and at most twice the cardinality. Every projected occurrence has a partner on the other side. This contradicts the prohibition on all-active supports.

The final predicate `Separates m k n` quantifies over one nonzero real polynomial in the $mk$ scalar row entries. Every array off its zero locus separates all real multisets of size $n$, and that locus's complement meets every product of infinite coordinate sets.

## Scope

The remaining mathematical input to this transfer is the local moment inequality. For the dyadic specialization $q=2^{-1/k}$ and $w=0$, the finite rank data in `MomentProfiles` suffice by `F6.kraft_strict`. The present file does not construct those local rank data from polynomial modules, nor does it establish the strict variable-base moment inequality unconditionally. It imposes no constraints on actual labels beyond finiteness and the indicated cardinalities. It neither identifies the minimum number of rows nor asserts success of every row list.

## Executable checks

`CheckGeoTree.lean` tests the row $(1,\epsilon)$ over the rationals and the two labels $(0,0)$ and $(\epsilon^2,-\epsilon)$. The observed polynomials coincide identically. Their order-zero vectors agree and their order-one vectors differ, while the order-one moment projections agree as required. The order-two moment projections differ. This last test pinpoints the error in comparing coefficients at an arbitrary later order.

The independent small example `F6.Geo.Test.full_small` proves `Separates 2 2 1` from the pairwise root count, choosing $q=3/5$, $w=0$. Two distinct polynomials of degree at most one agree at at most one of the two independent nodes. Their mass is at least $6/5$ and $2q^2=18/25\le1$. The proof goes through symbolic substitution, specialization and the real multiset endpoint. This control checks the concrete fraction-field instances and the quantifiers at a small size.

The companion `Dyadic.lean` proves `F6.Scan.profile_from_budget` from the greedy scan of actual equality columns and the row-budget premise. It uses the sorted short exponents to certify the two required seeds. It depends on `Scan.lean` and `GeoTree.lean`. It does not postulate strict mass.
