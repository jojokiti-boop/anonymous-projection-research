import ChartTarget
open Module LinearMap
namespace F19

/-- All coefficients of the formal lift and a remainder formula on the determinant chart.
Each coefficient recursion is given without the alternating sign. -/
def JetClaim : Prop :=
  ∀ {K X W H : Type} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup H] [Module K H]
    (P : H →ₗ[K] X →ₗ[K] W) (a : H) (R : W →ₗ[K] X), kernelChart P a R →
    ∀ v x, P a x = 0 →
      let D := R.comp (P v)
      (∀ n : ℕ, P a ((D ^ (n+1)) x) = P v ((D ^ n) x)) ∧
      ∀ t : K, LinearMap.det (chartMap P a R (a + t • v)) ≠ 0 →
        let y := adjInv (chartMap P a R (a + t • v)) x
        P (a + t • v) y = 0 ∧
        ∀ n : ℕ, y = (∑ i ∈ Finset.range n, (-t)^i • ((D ^ i) x)) +
          (-t)^n • ((D ^ n) y)

end F19
