import Param22
open Module LinearMap Submodule
noncomputable section
namespace F22
def PolyRankClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a, Function.Injective (val22 a) → top22 L a
def ReadRankClaim : Prop :=
  ∀ {D I U B : Type} [Fintype I] [Fintype U] [Fintype B]
    (G : (D → ℝ) → I → I → ℝ), chart22 G →
    ∀ f : (I → ℝ) →ₗ[ℝ] (U → ℝ) →ₗ[ℝ] (B → ℝ), read22 f →
    ∀ a t, Function.Injective (val22 (joint22 a t)) →
    ∀ b y, y ∈ span ℝ (Set.range (G b)) →
    finrank ℝ (range (f y)) ≤ finrank ℝ (range (f (eval22 G a t)))
end F22
