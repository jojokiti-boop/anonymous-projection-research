import Array21

namespace F23

/-- A nonzero symmetric bilinear form that vanishes on the diagonal
at all independent probes has rank at least three. -/
def SmallClaim : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ H : Fin (2*k) → Fin k → ℝ, Function.Injective (F20.atArray H) →
    ∀ q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, (∀ x y, q x y = q y x) →
    (∀ i, q (H i) (H i) = 0) → (¬ ∀ v w, q v w = 0) → 3 ≤ Module.finrank ℝ (LinearMap.range q)
end F23
