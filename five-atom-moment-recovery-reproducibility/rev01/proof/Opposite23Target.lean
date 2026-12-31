import Array21

namespace F23

/-- An independent array has an independent Gale partner. Independence
here concerns each array separately, not the concatenated tuple. -/
def OppositeClaim : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ H : Fin (2*k) → Fin k → ℝ, Function.Injective (F20.atArray H) →
    ∃ J : Fin (2*k) → Fin k → ℝ, Function.Injective (F20.atArray J) ∧
      (∀ q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, q (H i) (J i) = 0) ∧
      Submodule.span ℝ (Set.range J) = ⊤
end F23
