import Base24
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

/-- End of the (3,3) branch from a frame and paired ranks. Both slices and
the rank bounds on constrained maps are derived, not inputs. -/
def EndClaim : Prop :=
  ∀ {k : ℕ}, 4 ≤ k →
  ∀ (H J : Arr23 k) (C : Fin (2*k) → RMap Slots23 Labels) (b : Pair23),
    splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    finrank ℝ (range A) = 3 →
    (∀ x ∈ range A, (∀ y ∈ range A, b x y = 0) → x = 0) →
    (∀ x ∈ range B, (∀ y ∈ range B, b x y = 0) → x = 0) →
    (∃ e : Basis (Fin 3) ℝ (range A), (∀ j, ∃ i, A.rangeRestrict (H i) = e j) ∧
      ∃ i, ∀ j, e.coord j (A.rangeRestrict (H i)) ≠ 0) →
    let R := finrank ℝ (range (pairedEval24 (fun i => A.rangeRestrict (H i))
      (fun i => B.rangeRestrict (J i))))
    6 ≤ R → (k = 4 → 7 ≤ R) → False

end F24
