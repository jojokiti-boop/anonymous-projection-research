import Base25
open Module LinearMap
noncomputable section
namespace F25

/-- Complementary plane case. A third plane disjoint from both costs
one extra dimension. Crossing planes are counted up to three after
identifying all slots with the same plane. -/
def UpperClaim : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ {X Y : Type}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
    (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y)
    (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)),
    Side25 k x L q → Side25 k y M t → Link25 k x y L M D →
    ∀ u v, finrank ℝ (L u) = 2 → finrank ℝ (L v) = 2 → Disjoint (L u) (L v) →
    finrank ℝ D + q25 L u v + eps25 L u v ≤ 5

end F25
