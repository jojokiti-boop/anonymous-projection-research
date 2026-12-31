import Base25
open Module LinearMap
noncomputable section
namespace F25

/-- Infinitesimal symmetries of the null cone preserving every
selected plane, with repetitions counted only once in the cost. -/
def RulingClaim : Prop :=
  ∀ {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (x : Fin (2*k) → X) (L : Fin (2*k) → Submodule ℝ X)
    (q : X ≃ₗ[ℝ] Dual ℝ X), Side25 k x L q →
    ∀ u v, finrank ℝ (L u) = 2 → finrank ℝ (L v) = 2 → Disjoint (L u) (L v) →
    ∃ H : Submodule ℝ (X →ₗ[ℝ] X),
      (∀ h ∈ H, ∀ a, q a a = 0 → q (h a) a = 0) ∧
      (∀ h ∈ H, ∀ i, finrank ℝ (L i) = 2 → ∀ a ∈ L i, h a ∈ L i) ∧
      5 ≤ finrank ℝ H + q25 L u v + eps25 L u v

end F25
