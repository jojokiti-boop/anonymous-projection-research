import Param22
open Module LinearMap Submodule
noncomputable section
namespace F22
def ChartPairClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a b, Function.Injective (val22 a) → top22 L a → top22 L b →
    ∃ G, chart22 G ∧ span ℝ (Set.range (G a)) = ker (L a) ∧
      span ℝ (Set.range (G b)) = ker (L b)
end F22
