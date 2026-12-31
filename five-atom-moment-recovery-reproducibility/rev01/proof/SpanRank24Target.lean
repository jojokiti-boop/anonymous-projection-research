import Base24
open Module LinearMap F21 F22 F23
noncomputable section
namespace F24

/-- A lower bound for paired rank with no incidence, orthogonality,
or genericity assumption beyond the two full-spark conditions. -/
def SpanRankClaim : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ H J : Arr23 k, fullSpark21 (K := ℝ) k H →
    fullSpark21 (K := ℝ) k J → ∀ A B : RMap (Fin k) Slots23,
      finrank ℝ (range A) = 4 → finrank ℝ (range B) = 4 →
      4 ≤ finrank ℝ (range (pairedEval24 (fun i => A.rangeRestrict (H i))
        (fun i => B.rangeRestrict (J i))))

end F24
