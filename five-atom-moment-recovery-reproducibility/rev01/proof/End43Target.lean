import Base24

open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

/-- The four-dimensional image with ternary quotient. The quotient maps
are supplied, together with their null-plane property. The proof must
identify matching plane labels and derive both bounds on the count. -/
def End43Claim : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ H J : Arr23 k, Function.Injective (atArray H) →
  ∀ (C : Fin (2*k) → RMap Slots23 Labels) (b : Pair23), splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    finrank ℝ (range A) = 4 → Even (finrank ℝ (tangent22 C (range A))) →
    ∀ (P : range A →ₗ[ℝ] (Fin 3 → ℝ)) (Q : range B →ₗ[ℝ] (Fin 3 → ℝ)),
    Function.Surjective P → Function.Surjective Q →
    (∃ w : range A, w ≠ 0 ∧ w ∈ ker P) →
    (∀ L : Submodule ℝ (range A), (∀ x ∈ L, ∀ y ∈ L, b x.val y.val = 0) →
      finrank ℝ L ≤ 2 ∧ (finrank ℝ L = 2 → ker P ≤ L)) →
    (∃ w : range B, w ≠ 0 ∧ w ∈ ker Q) →
    (∀ M : Submodule ℝ (range B), (∀ x ∈ M, ∀ y ∈ M, b x.val y.val = 0) →
      finrank ℝ M ≤ 2 ∧ (finrank ℝ M = 2 → ker Q ≤ M)) →
    let R := finrank ℝ (range (pairedEval24 (fun i => P (A.rangeRestrict (H i)))
      (fun i => Q (B.rangeRestrict (J i)))))
    6 ≤ R → (k = 4 → 7 ≤ R) → False

end F24
