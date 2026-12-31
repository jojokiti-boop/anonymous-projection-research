import Base25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

def LocalClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] E) (h : I → V) (C : I → E →ₗ[ℝ] W)
    (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : range A ≃ₗ[ℝ] Dual ℝ (range A)),
    (∀ x y : range A, q x y = b x.val y.val) →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    (∀ i, C i (A (h i)) = 0) → finrank ℝ (range A) = 4 →
    let L := fun i => (ker (C i)).comap (range A).subtype
    let D := finrank ℝ (tangent22 C (range A))
    let d := finrank ℝ (ker (incidence C h))
    let n := (Finset.univ.filter (fun i => finrank ℝ (L i) = 1)).card
    let z := (Finset.univ.filter (fun i => finrank ℝ (L i) = 0)).card
    D = n + 2*z + d →
    ∀ H : Submodule ℝ (range A →ₗ[ℝ] range A),
      (∀ f ∈ H, ∀ i, finrank ℝ (L i) = 1 →
        q (f (A.rangeRestrict (h i))) (A.rangeRestrict (h i)) = 0) →
      (∀ f ∈ H, ∀ i, finrank ℝ (L i) = 2 → ∀ a ∈ L i, f a ∈ L i) →
      finrank ℝ H + 2*z ≤ n
end F25
