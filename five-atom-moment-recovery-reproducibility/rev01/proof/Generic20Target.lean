import Split20
import Mathlib.Algebra.MvPolynomial.Funext
noncomputable section
open F18
namespace F20

abbrev Vars (k m : ℕ) := Fin m × Fin k

def recovers {k m : ℕ} (H : Fin m → Fin k → ℝ) : Prop :=
  ∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ nonnegative 5,
    agree w (reports H X) (reports H Y) → moments w X Y

def atArray {k m : ℕ} (H : Fin m → Fin k → ℝ) :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Function.uncurry H)

def inhabitedByRat {k m : ℕ} (p : MvPolynomial (Vars k m) ℚ) :=
  ∃ G : Fin m → Fin k → ℚ, atArray (fun j a => (G j a : ℝ)) p ≠ 0

/-- Unconditional generic constancy of the actual five-label recovery predicate.
Both outcomes are allowed. Even the open set's rational point is certified. -/
def GenericClaim : Prop :=
  ∀ k m : ℕ, ∃ p : MvPolynomial (Vars k m) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
    ∀ H H' : Fin m → Fin k → ℝ, atArray H p ≠ 0 → atArray H' p ≠ 0 →
      (recovers H ↔ recovers H')

/-- One success at algebraically independent entries suffices. The geometric
success hypothesis remains an ordinary mathematical input. -/
def TransferClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (∃ H : Fin (2*k) → Fin k → ℝ, Function.Injective (atArray H) ∧ recovers H) →
    ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
      ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H
end F20
