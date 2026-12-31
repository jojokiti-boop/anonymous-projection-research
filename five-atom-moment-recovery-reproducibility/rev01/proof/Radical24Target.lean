import Base24
open Module LinearMap F23
noncomputable section
namespace F24

/-- A rank-three restriction on a four-space factors through a
nondegenerate ternary form. Every totally isotropic plane in the
four-space contains the full kernel of this quotient map. -/
def RadicalClaim : Prop :=
  ∀ (S : Submodule ℝ Space23) (b : Pair23), finrank ℝ S = 4 →
    (∀ x y, b x y = b y x) → finrank ℝ (range (restrict24 b S)) = 3 →
    ∃ (P : S →ₗ[ℝ] (Fin 3 → ℝ)) (q : (Fin 3 → ℝ) ≃ₗ[ℝ] Dual ℝ (Fin 3 → ℝ)),
      Function.Surjective P ∧ (∀ x y, q x y = q y x) ∧
      (∀ x y : S, q (P x) (P y) = b x.val y.val) ∧
      (∃ w : S, w ≠ 0 ∧ w ∈ ker P) ∧
      ∀ L : Submodule ℝ S, (∀ x ∈ L, ∀ y ∈ L, b x.val y.val = 0) →
        finrank ℝ L ≤ 2 ∧ (finrank ℝ L = 2 → ker P ≤ L)

end F24
