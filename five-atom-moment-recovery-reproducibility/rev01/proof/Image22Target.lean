import Odd21

noncomputable section
open Module LinearMap F18 F19 F21
namespace F22

/-- The radical is described by lifts into the actual image. The additive
form of the dimension formula makes sense also with fewer slots than
source dimensions. Neither an algebraic chart nor injectivity is required. -/
def imageRank22 {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E) : Prop :=
  ∃ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
    (∀ F, Ω F F = 0) ∧
    (∀ F, F ∈ ker Ω ↔ ∃ Y : V →ₗ[K] E, (∀ v, Y v ∈ range A) ∧
      ∀ i, C i (Y (H i)) = C i (A (F i))) ∧
    Even (finrank K (range Ω)) ∧
    finrank K (range Ω) + finrank K V * finrank K (range A) +
      (∑ i, finrank K (range A ⊓ ker (C i) : Submodule K E)) =
      Fintype.card I * finrank K (range A) + finrank K (ker (incidence C H))

/-- At a rank maximum, slot covectors annihilating incidence give the
formula whenever their common kernel lies in the image. The reverse
inclusion follows from first-order lifting. -/
def ImageRankClaim : Prop :=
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
    imageRank22 C H A

/-- Complementary ranks generate the needed annihilator at an incidence
maximum. The perfect pairing can be nonsymmetric, and no assumption is
imposed on its restriction to the image. -/
def ComplementaryGaleClaim : Prop :=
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
    (∀ z, z ∈ range A ↔ ∀ u, b z (B u) = 0) ∧ imageRank22 C H A

end F22
