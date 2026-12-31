import Tangent22
import Image22
import Track22Target

noncomputable section
open Module LinearMap F18 F19
namespace F22

variable {K V W E I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]

/-- These rank tests compare the chosen pair with solutions at every array
of maximum incidence rank. There is no tangent condition in the tests. -/
def profile22 (C : I → E →ₗ[K] W) (A : V →ₗ[K] E) : Prop :=
  ∀ R : I → V,
    (∀ L : I → V, finrank K (range (incidence C L)) ≤ finrank K (range (incidence C R))) →
    ∀ Y : V →ₗ[K] E, (∀ i, C i (Y (R i)) = 0) →
    finrank K (range Y) ≤ finrank K (range A) ∧
    ∀ i, finrank K (range ((C i).comp Y)) ≤ finrank K (range ((C i).comp A))

/-- The variations surject onto the actual constrained tangent space.
The form there is nondegenerate alternating and computes the value
of the alternating form on variations for every choice of lift. -/
def geometricRank22 (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E)
    (l : I → E →ₗ[K] K) : Prop :=
  let D := tangent22 C (range A)
  ∃ (Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K)
    (δ : (I → V) →ₗ[K] D) (β : D →ₗ[K] D →ₗ[K] K),
    (∀ g, β g g = 0) ∧ ker β = ⊥ ∧
    Function.Surjective δ ∧ ker δ = ker Ω ∧
    (∀ F R, Ω F R = β (δ F) (δ R)) ∧
    (∀ F, ∃ Y, incidence C H Y = incidence C F A) ∧
    (∀ F Y, incidence C H Y = incidence C F A →
      represents22 C A (δ F) Y ∧ ∀ R, Ω F R = ∑ i, l i (Y (R i))) ∧
    imageRad22 C H A Ω ∧
    finrank K D = finrank K (range Ω) ∧ Even (finrank K D) ∧
    finrank K D + finrank K V * finrank K (range A) +
      (∑ i, finrank K (range A ⊓ ker (C i) : Submodule K E)) =
      Fintype.card I * finrank K (range A) + finrank K (ker (incidence C H))

def MergeClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V),
    (∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (w : I → W →ₗ[K] K),
    (∀ i, C i (A (H i)) = 0) →
    (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
    (∀ z, (∀ i, w i (C i z) = 0) → z ∈ range A) →
    profile22 C A → geometricRank22 C H A (fun i => (w i).comp (C i))

/-- Actual complementary Gale images yield the tangent form and dimension
identity at a pair satisfying the rank tests. No assumption on the
restriction of b to the image of either solution. -/
def GaleMergeClaim : Prop :=
  ∀ {K V E W I U : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    [AddCommGroup U] [Module K U]
    (C : I → E →ₗ[K] W) (H : I → V),
    (∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (J : I → U) (B : U →ₗ[K] E)
      (b : E ≃ₗ[K] (E →ₗ[K] K)),
    (∀ q : V →ₗ[K] U →ₗ[K] K, ∑ i, q (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    (∀ i, C i (A (H i)) = 0) →
    (∀ i z, C i z = 0 → b z (B (J i)) = 0) →
    finrank K (range A) + finrank K (range B) = finrank K E →
    profile22 C A → geometricRank22 C H A (fun i => b.toLinearMap.flip (B (J i)))
end F22
