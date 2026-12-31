import Twin23Target
import Reduction23Target
import Small23Target
import Match23Target
open Module LinearMap F18 F19 F20 F21 F22
noncomputable section
namespace F23

/-- The residual geometric assertion. No declaration assumes this as an axiom.
Each of the three alternatives is to be excluded. -/
def terminal23 (k : ℕ) : Prop :=
  ∀ (H J : Arr23 k), Function.Injective (atArray H) →
  ∀ C : Fin (2*k) → RMap Slots23 Labels, cuts22 C →
  ∀ b : Pair23, splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    let r := finrank ℝ (range A)
    let s := finrank ℝ (range (pull23 b A))
    let D := finrank ℝ (tangent22 C (range A))
    s = finrank ℝ (range (pull23 b B)) →
    (r = 4 → Even D ∧ D ≠ 7 ∧ D ≠ 9) →
    ((r = 3 ∧ s = 3) ∨ (r = 4 ∧ s = 3) ∨ (r = 4 ∧ s = 4)) → False

/-- A single remaining geometric implication suffices for the rational open
upper bound. The lower bound has no geometric premise. -/
def FinishClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (terminal23 k → flatEight23 k ∧
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y)

end F23
