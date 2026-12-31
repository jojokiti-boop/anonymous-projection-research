import Base24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

/-- Normalization by a section. Neither a chart for X nor a constant Gram matrix is assumed. -/
def FlowClaim : Prop :=
  ∀ {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (H : Arr23 k), Function.Injective (atArray H) →
    ∀ (P : (Fin k → ℝ) →ₗ[ℝ] X), Function.Surjective P →
    ∀ q : X ≃ₗ[ℝ] Module.Dual ℝ X, (∀ x y, q x y = q y x) →
    (∀ i, q (P (H i)) (P (H i)) = 0) →
    ∀ F : Arr23 k, ∃ Z : (Fin k → ℝ) →ₗ[ℝ] X,
      (∀ i, q (P (H i)) (Z (H i) + P (F i)) = 0) ∧
      (∀ i j (a : ℝ), P (H i) = a • P (H j) →
        ∃ u : ℝ, Z (H i) + P (F i) = a • (Z (H j) + P (F j)) + u • P (H j))

/-- A map carrying opposite columns into the first projective marks must vanish. -/
def TraceClaim : Prop :=
  ∀ {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (H J : Arr23 k), Function.Injective (atArray H) →
    (∀ f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, f (H i) (J i) = 0) →
    Submodule.span ℝ (Set.range J) = ⊤ →
    ∀ (P : (Fin k → ℝ) →ₗ[ℝ] X) (Q : (Fin k → ℝ) →ₗ[ℝ] Y),
    Function.Surjective P → Function.Surjective Q →
    ∀ q : X ≃ₗ[ℝ] Module.Dual ℝ X, (∀ x y, q x y = q y x) →
    (∀ i, q (P (H i)) (P (H i)) = 0) →
    ∀ M : Y →ₗ[ℝ] X, (∀ i, ∃ a : ℝ, M (Q (J i)) = a • P (H i)) → M = 0
end F24
