import Inc
import Chart
open Module LinearMap F18
namespace F19

/-- No genericity or lifting hypothesis. A single nonempty chart for the
fixed encoders precedes the quantified solution and cokernel pair. -/
def OpenClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W),
    let P := family (V := V) C
    ∃ a R, kernelChart P a R ∧
      ∀ H, LinearMap.det (chartMap P a R H) ≠ 0 →
      ∀ (A : V →ₗ[K] E) (w : I → W →ₗ[K] K),
      (∀ i, C i (A (H i)) = 0) →
      (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
      (∀ z, (∀ i, w i (C i z) = 0) → z ∈ range A) →
      ∃ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
        (∀ F, Ω F F = 0) ∧ ker Ω = range (trivialChanges C A H) ∧
        Even (finrank K (range Ω))

/-- The two exceptional four-dimensional patterns cannot occur
anywhere on a common nonempty principal determinant chart. -/
def OpenFourClaim : Prop :=
  ∀ {K V E W : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (C : Fin 8 → E →ₗ[K] W),
    let P := family (V := V) C
    ∃ a R, kernelChart P a R ∧
      ∀ H, LinearMap.det (chartMap P a R H) ≠ 0 →
      ∀ (A : V →ₗ[K] E) (w : Fin 8 → W →ₗ[K] K),
      (∀ i, C i (A (H i)) = 0) →
      (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
      (∀ z, (∀ i, w i (C i z) = 0) → z ∈ range A) →
      (∀ i, H i ≠ 0) →
      (∃ e : Basis (Fin 4) K V,
        (∀ j, ∃ i, H i = e j ∧ ∀ x ∈ slice C A i, ∃ c : K, x = c • H i) ∧
        (∃ i, (∀ j, e.coord j (H i) ≠ 0) ∧ ∀ x ∈ slice C A i, ∃ c : K, x = c • H i)) →
      (let s := ∑ i, finrank K (slice C A i)
       s ≠ 8 ∧ s ≠ 10)
end F19
