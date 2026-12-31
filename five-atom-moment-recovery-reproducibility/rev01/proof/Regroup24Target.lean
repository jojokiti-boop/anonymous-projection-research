import Base24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

def sq24 (x : ℝ) : Fin 3 → ℝ := ![1,x,x^2]

/-- Comparison with the actual bilinear evaluation map on all labels. -/
def RegroupClaim : Prop :=
  ∀ {I X Y : Type} [Fintype I] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (x : I → X) (y : I → Y) (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (f : Y ≃ₗ[ℝ] (Fin 3 → ℝ))
    (u v c d : I → ℝ),
    (∀ i, e (x i) = c i • sq24 (u i)) → (∀ i, f (y i) = d i • sq24 (v i)) →
    ∀ s : Finset I, (∀ i ∈ s, c i ≠ 0) → (∀ i ∈ s, d i ≠ 0) →
    finrank ℝ (Submodule.span ℝ (Set.range (fun i : s => sqSegre (segrePt (u i) (v i))))) ≤
      finrank ℝ (range (pairedEval24 x y))

/-- One-sided no-graph property and orthogonality give a bound also
when the selected representatives do not exhaust all labels. -/
def GraphClaim : Prop :=
  ∀ {I X Y : Type} [Fintype I] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (x : I → X) (y : I → Y) (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (f : Y ≃ₗ[ℝ] (Fin 3 → ℝ))
    (u v c d : I → ℝ),
    (∀ i, e (x i) = c i • sq24 (u i)) → (∀ i, f (y i) = d i • sq24 (v i)) →
    (∀ i, x i = 0 ↔ y i = 0) →
    (∀ i j, x i ≠ 0 → x j ≠ 0 → (u i = u j ↔ v i = v j)) →
    (∀ b : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ, ∑ i, b (x i) (y i) = 0) →
    (∀ M : Y →ₗ[ℝ] X, (∀ i, ∃ a : ℝ, M (y i) = a • x i) → M = 0) →
    ∀ s : Finset I, 7 ≤ s.card → (∀ i ∈ s, x i ≠ 0) →
    (∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) →
    (∀ i, x i ≠ 0 → ∃ j ∈ s, u i = u j) →
    let R := finrank ℝ (range (pairedEval24 x y))
    6 ≤ R ∧ (s = Finset.univ → 7 ≤ R)
end F24
