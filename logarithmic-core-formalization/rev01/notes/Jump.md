# Dimension jump on score cuts

`Jump.lean` imports `Space` and `Scan`. For any field and any finite family of equality constraints on evaluations, write \(F_z\) for the subspace of polynomial tuples obeying the constraints and supported on \(x^j y_v\ge z\). Assume \(0<x<1\), \(y_v>0\), \(z>0\). The theorem `F6.Space.finite_space` proves this space is finite dimensional.

Suppose a priority orders monomials by decreasing score, with any permitted tie order, and the scan of the equality map accepts exactly \(j<b_v\). These are explicit inputs to `F6.Space.jump`. The finite coordinate basis on the allowed support has rank equal to the number of allowed positions. The image of its span equals the span of accepted columns on that cut by `cut_span`. Each reduction involves only earlier positions or the original column, and even positions tied at the threshold belong to the cut. Rank–nullity in `dimension_count` gives
\[
\dim F_z=\#\{(v,j):x^jy_v\ge z,\ j\ge b_v\}.
\]
Both counts are represented by finite cuts, using a sufficiently large cutoff on each vertex for the count of all positions. The same cutoff works for \(z/x\). Shifting each exponent by one and cancelling the two finite sums gives the exact identity
\[
\dim F_z=\dim F_{z/x}+\#\{v:x^{b_v}y_v\ge z\}.
\]
No genericity of the evaluation points or positivity of \(b_v\) enters this calculation. The scan and its score order are supplied separately. The proof uses no choice of a polynomial matrix basis or determinant degree.
