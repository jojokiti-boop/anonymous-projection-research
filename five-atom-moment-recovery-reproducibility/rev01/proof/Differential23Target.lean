import Motion23Target
import Balance22Target

open Module LinearMap F18 F19 F22

namespace F23

/-- Balance for the differential motion criterion. Rank maxima are not
assumed here. The separate task of proving motion remains explicit. -/
def DifferentialClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → RMap E W), fixed23 ℚ C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    ∀ A : RMap V E, (∀ i, C i (A (H i)) = 0) → motion23 C H A →
    (finrank ℝ (tangent22 C (range A)) + finrank ℝ (V → ℝ) * finrank ℝ (range A) +
      (∑ i, finrank ℝ (range A ⊓ ker (C i) : Submodule ℝ (E → ℝ))) =
      Fintype.card I * finrank ℝ (range A) + finrank ℝ (ker (incidence C H))) ∧
    ∀ F Y, incidence C H Y = incidence C F A → ∃ g, represents22 C A g Y

end F23
