# Auxiliary coefficient proof

`Saturation.lean` proves the last obstruction in the alternative saturation argument. The declarations are in `F6.Saturation`. The proof uses the definition of `F6.Restart.flow` and is independent of the analytic rigidity argument.

For \(N\ge2\) and \(0<d<k\), multiplying any polynomial by \(L(X)=\sum_{j<N}X^{jd}\) preserves the constant coefficient and adds that coefficient to the coefficient in degree \(d\). Iterating gives \([X^d]L(X)^k=k\). The coefficient of \(X^d\) in \(c(1+X^k)^m\) is zero for every scalar \(c\) and every natural \(m\). In characteristic zero the polynomials differ. Over the reals only finitely many inputs can give equality. The theorem `interval_obstruction` specializes this to \(d=k-1\), \(m=(N-1)d\).

`flow_power` raises the actual restarted flow with constant incidence count and ladder exponents to the power \(k\). Then `no_flat_flow` rules out constancy on a nonempty interval. The endpoint conclusion `strict_of_saturated` assumes monotonicity and agreement with this flow on the interior. The combined proof in Seal.lean uses no_flat_flow directly, with rank and agreement derived from the actual scan.

`CheckSaturation.lean` prints the nine theorem types and axiom dependencies. It checks the obstruction at \(k=N=2\), and shows that equality is possible if \(N=1\) or if \(d=k\) with \(N=2\). The accepted run is in `Saturation.log`.
