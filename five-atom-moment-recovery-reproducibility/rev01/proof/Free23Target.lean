import Param22
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Derivation.Basic

namespace F23

/-- A jointly independent tuple permits arbitrary coefficient velocities
at fixed array, even when the chosen generator list is redundant. -/
def FreeClaim : Prop :=
  ∀ {D I : Type} [Fintype I] (G : (D → ℝ) → I → I → ℝ), F22.chart22 G →
    ∀ (a : D → ℝ) (t : I → ℝ), Function.Injective (F22.val22 (F22.joint22 a t)) →
    ∀ u : I → ℝ, ∃ d : Derivation ℚ ℝ ℝ, (∀ j, d (a j) = 0) ∧
      ∀ j, d (F22.eval22 G a t j) = F22.eval22 G a u j

end F23
