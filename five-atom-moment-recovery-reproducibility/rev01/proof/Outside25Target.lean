import Base25
open Module LinearMap
noncomputable section
namespace F25

/-- Three columns outside the two complementary planes can be chosen
with distinct directions in each of the two quotient spaces. -/
def OutsideClaim : Prop :=
  ∀ {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (x : Fin (2*k) → X) (L : Fin (2*k) → Submodule ℝ X)
    (q : X ≃ₗ[ℝ] Dual ℝ X), Side25 k x L q →
    ∀ u v, finrank ℝ (L u) = 2 → finrank ℝ (L v) = 2 → Disjoint (L u) (L v) →
    ∃ i : Fin 3 → Fin (2*k), (∀ j, x (i j) ∉ L u ∧ x (i j) ∉ L v) ∧
      (∀ j l, ∀ c : ℝ, x (i j) - c • x (i l) ∈ L u → j = l) ∧
      (∀ j l, ∀ c : ℝ, x (i j) - c • x (i l) ∈ L v → j = l)
end F25
