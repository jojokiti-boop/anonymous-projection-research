import Mass20
open F18 F19 LinearMap
noncomputable section
namespace F20

/-- A nonzero vector of nonnegative masses can be split into strictly
positive masses on the same number of labels by repeating locations.
All additive statistics are preserved by this single splitting. -/
def SplitClaim : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∃ i, 0 < w i) →
    ∃ (p : Fin n → Fin n) (z : Fin n → ℝ), (∀ i, 0 < z i) ∧
      ∀ f : Fin n → ℝ, (∑ i, z i * f (p i)) = ∑ i, w i * f i

/-- A strictly positive rational menu chosen before dimension, width
and directions is sufficient and necessary for the full zero-padded
five-label model. Ties, repeated positions and the zero measure are allowed. -/
def StrictFiveClaim : Prop :=
  ∃ T : Finset (Masses 5),
    (↑T : Set _) ⊆ admissible true 5 ∩ rational 5 ∧
    ∀ (k m : ℕ) (H : Fin m → Fin k → ℝ),
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ nonnegative 5,
        agree w (reports H X) (reports H Y) → moments w X Y) ↔
      (∀ w ∈ T, ∀ p : Fin m → Tag, (∀ j, budget w (p j)) →
        ∀ A ∈ ker (incidence (fun j => encoder (p j)) H),
        moments w (sites A Sum.inl) (sites A Sum.inr))
end F20
