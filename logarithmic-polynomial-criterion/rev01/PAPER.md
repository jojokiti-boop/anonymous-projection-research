# An uncapped polynomial sufficient test for sorted projections
Kotaro Tanzawa, independent researcher, Japan. Unrefereed, 31 December 2026.

## Theorem
For integers k≥2,n≥1,m≥1, set d=k−1, p=m/k, and
P(T)=T^d−(d/k)T^k−[d(p+1)/(d+k)]T^(d+k).
If 0<T<1, P(T)≥0, and (2n)^k<2^m(1+P(T))^k, there exists a nonzero real polynomial in the row-matrix entries, chosen before all input data, such that every real array outside its zero set separates all n-point multisets through their row-projection multisets. Smaller equal cardinalities follow by common padding (ordinary). This is F6.Geo.separate_P, not a profile assumption. No arbitrary-list, weighted, erasure, minimum, or stability claim.

## Proof outline
The exact source closure supplies the score-ordered polynomial scan and geometry-to-real bridge from the prior Core02 record (DOI 10.5281/zenodo.25828335). Let d=k−1; at x∈(0,1) write u=x^k, y_v=(1+u)^(-D_v/k), w_v=x^b_v y_v and F_b=Σ_v w_v, where D_v counts incident rows and b_v is the scan exponent. Sum the adjacent-cutoff rank bound with finite threshold gaps; shifted thresholds vanish above u. The clipped inequality gives
(1+u)xF_b'(x)≥Σ_v b_v(w_v−u)_+≥b_j(w_j−u).
When a scan branch starts with one zero and Y=(1+u)^(-p)>x, the score cutoff Y contains every constant column and no positive powers, so this branch has one zero and another exponent j in [1,d]. The comparison j(x^j y−x^(d+1))≥d x^d(y−x) follows by telescoping x^j−x^d, and retains the subtracted term. Hence xF_b'≥d x^d(Y−x)/(1+x^k) there. At Y≤x keep monotonicity. The tangent Y≥1−p x^k yields F_b'≥P'=d x^(d−1)[1−x−(p+1)x^k]. Apply the finite-branch minimum argument from zero to T, and weak monotonicity from T to one; if all branches start with at least two zeros use P(T)≤T^d<1. The first nontrivial split gain is at least 1+P(T), child masses at least one. The fixed exceptional-polynomial transfer and residual support argument of Core02 give a contradiction: an unequal pair sharing all reports has at most 2n distinct residual labels, every one active in every row, of total mass at most 2n·2^(-m/k).
The author-side checked formal argument is supplied as source, including Clip, Window, PrimitiveGap, Uncapped, GlobalP, GeoTree, Finish and Gain. The author-side Lean compilation is reported, but independent compilation of this release has not yet been reproduced. The prose is a proof outline and the separate finite scalar arithmetic was independently rerun.

## First successes in the one-row-saving band
The unique m has 2^m<(2n)^k≤2^(m+1). First means least n passing this *particular* criterion, not minimal direction count.
| k | n | m | T |
|---:|---:|---:|---:|
| 2 | 3 | 5 | 1/4 |
| 3 | 7 | 11 | 7/16 |
| 4 | 3 | 10 | 1/2 |
| 5 | 7 | 19 | 1/2 |
| 6 | 9 | 25 | 1/2 |
| 7 | 3 | 18 | 5/8 |
| 8 | 21 | 43 | 5/8 |
| 9 | 3 | 23 | 95/128 |
| 10 | 5 | 33 | 3/4 |
The source proves first_P_2 through first_P_10, including every preceding size and parameter. The 52 rational exclusions exploit the tangent P(t)≤P(x)+Q(x)(t^d−x^d) for Q(x)=1−x−(p+1)x^k≥0, thus P(t)≤P(x)+Q(x). The exact certificate checker verifies all scalar comparisons.

## Separate planar comparison
Seventeen.lean states Separates 10 2 17 and failure of the old geometric test for every parameter. This is a separate derivative-window witness, not a P-table entry or best known planar count. The publicly fixed 8-direction / 18-point work (DOI https://doi.org/10.5281/zenodo.25823784) already gives a stronger individual bound. No new mathematical optimality, priority, or human peer review is claimed.
