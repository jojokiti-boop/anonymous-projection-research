import Base24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

/-- Two compatible ternary projections at actual opposite arrays.
The comparison concerns zeros of Gram entries, not their values. -/
def TernaryClaim : Prop :=
  ∀ {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y],
    4 ≤ k → finrank ℝ X = 3 → finrank ℝ Y = 3 →
    ∀ H J : Arr23 k, Function.Injective (atArray H) →
    (∀ f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, f (H i) (J i) = 0) →
    Submodule.span ℝ (Set.range J) = ⊤ →
    ∀ (P : (Fin k → ℝ) →ₗ[ℝ] X) (Q : (Fin k → ℝ) →ₗ[ℝ] Y),
    Function.Surjective P → Function.Surjective Q →
    ∀ (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y),
    (∀ x y, q x y = q y x) → (∀ x y, t x y = t y x) →
    let x := P ∘ H
    let y := Q ∘ J
    (∀ i, q (x i) (x i) = 0) → (∀ i, t (y i) (y i) = 0) →
    (∀ i j, q (x i) (x j) = 0 ↔ t (y i) (y j) = 0) →
    let R := finrank ℝ (range (pairedEval24 x y))
    (∃ e : Basis (Fin 3) ℝ X, (∀ j, ∃ i, x i = e j) ∧
      ∃ i, ∀ j, e.coord j (x i) ≠ 0) ∧ 6 ≤ R ∧ (k = 4 → 7 ≤ R)

/-- Polynomial comparison of the exact Gram entries after taking probes. -/
def GramClaim : Prop :=
  ∀ {k : ℕ} (H J : Arr23 k) (C : Fin (2*k) → RMap Slots23 Labels)
    (A B : RMap (Fin k) Slots23), twin23 C H J A B →
    ∀ b : Pair23, splitRat23 b →
    ∀ i j, b (A (H i)) (A (H j)) = 0 ↔ b (B (J i)) (B (J j)) = 0

/-- This is the (3,3) branch of terminal23. Even the parity premise and
the explicit equality of opposite pullback ranks have been dropped. -/
def Close33Claim : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ H J : Arr23 k, Function.Injective (atArray H) →
  ∀ C : Fin (2*k) → RMap Slots23 Labels, cuts22 C →
  ∀ b : Pair23, splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    finrank ℝ (range A) = 3 → finrank ℝ (range (pull23 b A)) = 3 → False
end F24
