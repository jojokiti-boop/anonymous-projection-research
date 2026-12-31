import PolyRank22Target
import ChartPair22Target
open Module LinearMap Submodule
noncomputable section
namespace F22

/-- The kernel generator chart is chosen once. One vector obtained from
independent coefficients maximizes every rational linear matrix readout
at once, across ALL maximum-rank parameter fibres. -/
def ProfileClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a : D → ℝ, Function.Injective (val22 a) →
    top22 L a ∧ ∃ G, chart22 G ∧ span ℝ (Set.range (G a)) = ker (L a) ∧
      ∀ t, Function.Injective (val22 (joint22 a t)) →
      let x := eval22 G a t
      x ∈ ker (L a) ∧
      ∀ {U B : Type} [Fintype U] [Fintype B]
      (f : (I → ℝ) →ₗ[ℝ] (U → ℝ) →ₗ[ℝ] (B → ℝ)), read22 f →
      ∀ b, top22 L b → ∀ y ∈ ker (L b),
        finrank ℝ (range (f y)) ≤ finrank ℝ (range (f x))
end F22
