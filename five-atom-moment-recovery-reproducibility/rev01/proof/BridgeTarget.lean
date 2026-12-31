import Open
open Module LinearMap F18
namespace F19

/-- A single open set precludes the two slice counts for every
complementary-rank Gale pair. The pairing need not be symmetric. -/
def GaleFourClaim : Prop :=
  ∀ {K V E W U : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U]
    (C : Fin 8 → E →ₗ[K] W),
    let P := family (V := V) C
    ∃ a R, kernelChart P a R ∧
      ∀ H, LinearMap.det (chartMap P a R H) ≠ 0 →
      ∀ (A : V →ₗ[K] E) (J : Fin 8 → U) (D : U →ₗ[K] E)
        (b : E ≃ₗ[K] (E →ₗ[K] K)),
      (∀ d : V →ₗ[K] U →ₗ[K] K, ∑ i, d (H i) (J i) = 0) →
      Submodule.span K (Set.range J) = ⊤ →
      (∀ i, C i (A (H i)) = 0) →
      (∀ i z, C i z = 0 → b z (D (J i)) = 0) →
      finrank K (range A) + finrank K (range D) = finrank K E →
      (∀ i, H i ≠ 0) →
      (∃ e : Basis (Fin 4) K V,
        (∀ j, ∃ i, H i = e j ∧ ∀ x ∈ slice C A i, ∃ c : K, x = c • H i) ∧
        (∃ i, (∀ j, e.coord j (H i) ≠ 0) ∧ ∀ x ∈ slice C A i, ∃ c : K, x = c • H i)) →
      (let s := ∑ i, finrank K (slice C A i)
       s ≠ 8 ∧ s ≠ 10)
end F19
