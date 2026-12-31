import Base25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

def PlaneClaim : Prop := ∀ k : ℕ, 4 ≤ k → F24.plane44 k

def TerminalClaim : Prop := ∀ k : ℕ, 4 ≤ k → F23.terminal23 k

def FinishClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (flatEight23 k ∧
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y)

end F25
