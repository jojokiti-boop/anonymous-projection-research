import Least25
import Design25
import Completion25

open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section

example : ∀ k : ℕ, 4 ≤ k →
    IsLeast {m : ℕ | ∃ H : Fin m → Fin k → ℝ, recovers H} (2*k) ∧
    IsLeast {m : ℕ | ∃ H : Fin m → Fin k → ℚ,
      recovers (fun j i => (H j i : ℝ))} (2*k) := F25.leastClaim

example : ∀ k : ℕ, 4 ≤ k →
    (flatEight23 k ∧
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y) := F25.finishClaim

example : ∀ k : ℕ, 4 ≤ k → F24.plane44 k := F25.planeClaim
example : ∀ k : ℕ, 4 ≤ k → F23.terminal23 k := F25.terminalClaim
#print F18.agree
#print F18.reports
#print F18.moments
#print F18.nonnegative
#print F20.recovers
#print F25.LeastClaim
#print F25.FinishClaim
#print axioms F25.leastClaim
#print axioms F25.finishClaim
#print axioms F19.galeFourClaim

#print F25.PlaneClaim
#print F25.TerminalClaim
#print F25.FinishClaim
#print axioms F25.planeClaim
#print axioms F25.terminalClaim
#print axioms F25.finishClaim
example : ∀ k : ℕ, 4 ≤ k → F24.plane44 k := F25.planeClaim
example : ∀ k : ℕ, 4 ≤ k → F23.terminal23 k := F25.terminalClaim
example : F25.FinishClaim := by
  intro k hk
  obtain ⟨u,l⟩ := F24.finishPlaneClaim k hk
  exact ⟨u (F25.planeClaim k hk),l⟩

example : F25.DesignMinorClaim := F25.designMinorClaim
example : F25.CompletionClaim := F25.completionClaim
#print F25.DesignMinorClaim
#print F25.CompletionClaim
#print axioms F25.designMinorClaim
#print axioms F25.completionClaim
