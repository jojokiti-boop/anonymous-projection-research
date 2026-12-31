import Base25
open Module LinearMap
noncomputable section
namespace F25

/-- Exactly one distinct plane, with arbitrary repetitions. -/
def OnePlaneClaim : Prop :=
  ∀ {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y], 4 ≤ k →
    ∀ (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
      (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
      (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y)
      (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)),
    Side25 k x L q → Side25 k y M t → Link25 k x y L M D →
    ∀ u, finrank ℝ (L u) = 2 → (∀ i, finrank ℝ (L i) = 2 → L i = L u) → False

/-- Two distinct planes, but no complementary pair anywhere. -/
def MeetPlaneClaim : Prop :=
  ∀ {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y], 4 ≤ k →
    ∀ (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
      (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
      (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y)
      (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)),
    Side25 k x L q → Side25 k y M t → Link25 k x y L M D →
    ∀ u v, finrank ℝ (L u) = 2 → finrank ℝ (L v) = 2 → L u ≠ L v →
    (∀ i j, finrank ℝ (L i) = 2 → finrank ℝ (L j) = 2 → ¬ Disjoint (L i) (L j)) → False

/-- In dimension four, any plane slot forces a complementary pair. -/
def PairPlaneClaim : Prop :=
  ∀ {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y], 4 ≤ k →
    ∀ (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
      (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
      (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y)
      (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)),
    Side25 k x L q → Side25 k y M t → Link25 k x y L M D →
    (∃ i, finrank ℝ (L i) = 2) →
      ∃ u v, finrank ℝ (L u) = 2 ∧ finrank ℝ (L v) = 2 ∧ Disjoint (L u) (L v)

end F25
