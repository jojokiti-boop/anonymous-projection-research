import Ternary24Target
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

def Close43Claim : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ H J : Arr23 k, Function.Injective (atArray H) →
  ∀ C : Fin (2*k) → RMap Slots23 Labels, cuts22 C →
  ∀ b : Pair23, splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    finrank ℝ (range A) = 4 → finrank ℝ (range (pull23 b A)) = 3 → False

/-- The sole remaining branch of the terminal implication. -/
def terminal44 (k : ℕ) : Prop :=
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
    (r = 4 ∧ s = 4) → False

def ReduceClaim : Prop := ∀ k : ℕ, 4 ≤ k → (terminal23 k ↔ terminal44 k)

/-- A single remaining geometric implication suffices for the rational open
upper bound. The lower bound has no geometric premise. -/
def FinishClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (terminal44 k → flatEight23 k ∧
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y)

end F24
