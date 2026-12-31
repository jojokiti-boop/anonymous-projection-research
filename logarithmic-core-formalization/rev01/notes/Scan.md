# From block differences to a greedy prefix

The Lean file `Scan.lean` works over an arbitrary field. A column is indexed by a label and a natural exponent. Its actual coordinates are the differences of the monomial evaluations over every specified ordered pair in every row. Redundant constraints and zero coordinates are allowed.

## The rank computation

1. `make_priority` ranks all monomials by the cardinality of their strict predecessor set, with ties broken by an enumeration of the finite label type. Positive masses and $0<x<1$ give finite predecessor sets by geometric decay. Multiplying two monomials by a common power preserves strict precedence.
2. `scan_exists` defines a skip by membership in the span of **all** preceding columns, propagates skips by the linear diagonal shift and takes the first skip at each label. An annihilator supported only on the rows incident to that label supplies its cap in `column_cap`. This includes the empty support, whose annihilator is one.
3. `independent`, `reduce_all` and `tails` prove independence of the kept columns and their triangular spanning property. Hence the all-predecessors test agrees with the usual greedy scan against earlier retained columns. The natural-number recursion is a proof of existence, with no executable pivot algorithm over arbitrary fields assumed.
4. `cut_rank` identifies the number of independent retained columns above each threshold with the corresponding span dimension. The reduction theorem puts every competing independent cut inside the greedy span, including equal-score levels. `count_dominates` gives the exact inequality between the two `F6.Restart.count` functions.
5. `prefixFree` expands the evaluation constraints in the monomial coefficients. Linear independence forces every coefficient below each cut to vanish. The existing product-of-differences lemma therefore applies to distinct messages. `sorted` constructs the required label ordering.

## Interfaces

* `respects` identifies the evaluated leaders minus triangular tails as genuine row-compatible columns. For any subset of labels, `presentation` restricts both coordinates and labels of the tails, proves discarded terms vanish, and supplies the triangular presentation used by the cokernel argument. Its input maps must contain the restricted columns in their ranges.
* `strict_from_budget` constructs the finite set of all capped independent prefixes and applies the strict ladder theorem. The remaining input at this interface is the row budget for the actual scanned data. Constructing that budget from the local deletion spaces is a separate issue. The result uses prescribed rows and distinct messages and does not assert genericity by itself.

Use `CheckScan.lean` for axiom reports and the full types of the joint interfaces. The file imports the existing local modules `Order`, `Cokernel`, `Assembly` and `Rigid`.

## Restricted evaluation spaces

The companion file `Principal.lean` supplies actual polynomial representatives of the triangular columns. Every nonzero coefficient lies at or above the score of the leader. The evaluation identity and the block constraints give membership in the filtered polynomial space. The square restriction is the linear map whose columns are these evaluations, restricted to the chosen labels. At each threshold its range is contained in the range of the evaluation map of the full filtered space. Rank-nullity then bounds the threshold cardinality by this evaluation rank plus the square nullity. The same nullities satisfy the triangular presentation, with one choice for all thresholds. See `CheckPrincipal.lean` for the interface and axiom reports.
