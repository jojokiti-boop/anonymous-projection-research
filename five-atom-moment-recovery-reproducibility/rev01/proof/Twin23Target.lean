import Image23Target
import Opposite23Target
open Module LinearMap F18 F22
open scoped Classical
noncomputable section
namespace F23

abbrev Arr23 (k : ℕ) := Fin (2*k) → Fin k → ℝ
variable {k : ℕ} {E W : Type} [Fintype E] [Fintype W]

/-- Mark the exact last common information at the two solutions.
The equalities in the polynomial test are over the rationals. -/
def twin23 (C : Fin (2*k) → RMap E W) (H J : Arr23 k)
    (A B : RMap (Fin k) E) : Prop :=
  Function.Injective (F20.atArray J) ∧
  (∀ q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, q (H i) (J i) = 0) ∧
  Submodule.span ℝ (Set.range J) = ⊤ ∧
  probe23 C H A ∧ probe23 C J B ∧
  finrank ℝ (range A) = finrank ℝ (range B) ∧
  (∀ i, finrank ℝ (range ((C i).comp A)) = finrank ℝ (range ((C i).comp B))) ∧
  (∀ p, val22 (joint22 (Function.uncurry H) (entries23 A)) p = 0 ↔
        val22 (joint22 (Function.uncurry J) (entries23 B)) p = 0) ∧
  ∀ b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ),
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    (∀ X : RMap (Fin k) E, (∀ i, C i (X (H i)) = 0) → ∀ v u, b (X v) (B u) = 0) ∧
    2 * finrank ℝ (range A) ≤ finrank ℝ (E → ℝ) ∧
    (2 * finrank ℝ (range A) = finrank ℝ (E → ℝ) →
      geometricRank22 C H A (fun i => b.toLinearMap.flip (B (J i))))

/-- The opposite array is chosen before the constraint encoders. -/
def TwinClaim : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ H : Arr23 k, Function.Injective (F20.atArray H) →
    ∃ J : Arr23 k, Function.Injective (F20.atArray J) ∧
    ∀ {E W : Type} [Fintype E] [Fintype W] (C : Fin (2*k) → RMap E W), cuts22 C →
      ∃ A B : RMap (Fin k) E, twin23 C H J A B
end F23
