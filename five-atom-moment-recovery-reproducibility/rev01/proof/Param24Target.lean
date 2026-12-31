import Conic21Target
import Mathlib.Data.Real.Basic

open Module
namespace F24

/-- Two orthogonal null vectors in a nondegenerate ternary space lie on
one line. The second vector is allowed to vanish. -/
def NullPairClaim : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X],
    finrank ℝ X = 3 → ∀ q : X ≃ₗ[ℝ] Dual ℝ X, (∀ u v, q u v = q v u) →
    ∀ x y : X, x ≠ 0 → q x x = 0 → q y y = 0 →
      (q x y = 0 ↔ ∃ a : ℝ, y = a • x)

/-- One affine conic chart works for the entire finite spanning family.
It includes repeated projective points and all zero vectors. -/
def ParamClaim : Prop :=
  ∀ {X I : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype I],
    finrank ℝ X = 3 → ∀ q : X ≃ₗ[ℝ] Dual ℝ X, (∀ u v, q u v = q v u) →
    ∀ x : I → X, Submodule.span ℝ (Set.range x) = ⊤ → (∀ i, q (x i) (x i) = 0) →
      ∃ (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (t c : I → ℝ),
        ∀ i, e (x i) = c i • ![1, t i, (t i)^2]

end F24
