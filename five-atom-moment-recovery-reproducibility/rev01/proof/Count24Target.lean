import Base24
open Module LinearMap F23
noncomputable section
namespace F24

/-- Count any covering list of projective null marks. The scale c may
vanish, and different members of the list may represent the same line. -/
def CountClaim : Prop :=
  ∀ {k : ℕ} {X J : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [Fintype J], finrank ℝ X = 3 →
    ∀ q : X ≃ₗ[ℝ] Module.Dual ℝ X, (∀ x y, q x y = q y x) →
    ∀ (H : Arr23 k) (P : (Fin k → ℝ) →ₗ[ℝ] X), Function.Surjective P →
    ∀ (x : J → X) (t : Fin (2*k) → J) (c : Fin (2*k) → ℝ),
      (∀ j, x j ≠ 0) → (∀ j, q (x j) (x j) = 0) →
      (∀ i, P (H i) = c i • x (t i)) →
      (∀ F : Arr23 k, ∃ (Z : (Fin k → ℝ) →ₗ[ℝ] X) (v : J → X) (u : Fin (2*k) → ℝ),
        (∀ j, q (x j) (v j) = 0) ∧
        ∀ i, Z (H i) + P (F i) = c i • v (t i) + u i • x (t i)) →
      k + 4 ≤ Fintype.card J

/-- Select at least eight distinct active marks using the first-order
null and proportionality equations, including the zero multiplier. -/
def EightClaim : Prop :=
  ∀ {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X],
    4 ≤ k → finrank ℝ X = 3 →
    ∀ q : X ≃ₗ[ℝ] Module.Dual ℝ X, (∀ x y, q x y = q y x) →
    ∀ (H : Arr23 k) (P : (Fin k → ℝ) →ₗ[ℝ] X), Function.Surjective P →
      (∀ i, q (P (H i)) (P (H i)) = 0) →
      (∀ F : Arr23 k, ∃ Z : (Fin k → ℝ) →ₗ[ℝ] X,
        (∀ i, q (P (H i)) (Z (H i) + P (F i)) = 0) ∧
        ∀ i j, P (H j) ≠ 0 → ∀ a : ℝ, P (H i) = a • P (H j) →
          ∃ u : ℝ, Z (H i) + P (F i) = a • (Z (H j) + P (F j)) + u • P (H j)) →
      (∃ i, P (H i) ≠ 0) →
      ∃ s : Finset (Fin (2*k)), 8 ≤ s.card ∧ (∀ i ∈ s, P (H i) ≠ 0) ∧
        (∀ i ∈ s, ∀ j ∈ s, ∀ a : ℝ, P (H i) = a • P (H j) → i = j)

end F24
