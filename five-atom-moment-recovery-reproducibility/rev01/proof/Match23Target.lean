import Twin23Target
open Module LinearMap
open scoped Classical
noncomputable section
namespace F23

def pull23 {V E : Type} (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ))
    (A : RMap V E) := (b.toLinearMap.comp A).compl₂ A

/-- Pullback rank agrees for the very same transported pair, for
each rational ambient pairing. No symmetry assumption is needed. -/
def MatchClaim : Prop :=
  ∀ {k : ℕ} {E W : Type} [Fintype E] [Fintype W]
    (C : Fin (2*k) → RMap E W) (H J : Arr23 k) (A B : RMap (Fin k) E),
    twin23 C H J A B →
    ∀ b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ),
    (∀ i j, ∃ r : ℚ, b (Pi.single i 1) (Pi.single j 1) = (r : ℝ)) →
    finrank ℝ (range (pull23 b A)) = finrank ℝ (range (pull23 b B))

end F23
