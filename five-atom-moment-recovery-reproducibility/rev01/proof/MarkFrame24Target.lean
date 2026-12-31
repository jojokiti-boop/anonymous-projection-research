import Param24Target
open Module
namespace F24

/-- The actual ternary null vectors contain a projective frame. The
selected indices constrain only distinctness and nonvanishing, and the
entire family supplies the span. -/
def MarkFrameClaim : Prop :=
  ∀ {I X : Type} [Fintype I] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X],
    finrank ℝ X = 3 → ∀ q : X ≃ₗ[ℝ] Dual ℝ X, (∀ u v, q u v = q v u) →
    ∀ x : I → X, Submodule.span ℝ (Set.range x) = ⊤ → (∀ i, q (x i) (x i) = 0) →
    ∀ s : Finset I, 8 ≤ s.card → (∀ i ∈ s, x i ≠ 0) →
      (∀ i ∈ s, ∀ j ∈ s, ∀ a : ℝ, x i = a • x j → i = j) →
    ∃ e : Basis (Fin 3) ℝ X, (∀ j, ∃ i, x i = e j) ∧
      ∃ i, ∀ j, e.coord j (x i) ≠ 0

end F24
