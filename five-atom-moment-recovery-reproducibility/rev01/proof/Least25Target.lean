import Finish25Target
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

def LeastClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    IsLeast {m : ℕ | ∃ H : Fin m → Fin k → ℝ, recovers H} (2*k) ∧
    IsLeast {m : ℕ | ∃ H : Fin m → Fin k → ℚ,
      recovers (fun j i => (H j i : ℝ))} (2*k)
end F25
