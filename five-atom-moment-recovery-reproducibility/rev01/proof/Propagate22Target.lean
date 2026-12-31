import Param22
open Module LinearMap Submodule
noncomputable section
namespace F22

/-- A polynomial vanishing on one independent fibre vanishes on every
maximum-rank fibre. The rank of the first fibre is a conclusion of PolyRank22. -/
def PropagateClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a (t : I → ℝ), Function.Injective (val22 (joint22 a t)) →
    ∀ p : MvPolynomial (D ⊕ I) ℚ, (∀ x ∈ ker (L a), val22 (joint22 a x) p = 0) →
    ∀ b, top22 L b → ∀ y ∈ ker (L b), val22 (joint22 b y) p = 0

/-- A single pair tests all polynomial relations on all maximum-rank pairs. -/
def PairGenericClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a (t : I → ℝ), Function.Injective (val22 (joint22 a t)) →
    ∃ x ∈ ker (L a), ∀ p : MvPolynomial (D ⊕ I) ℚ, val22 (joint22 a x) p = 0 →
      ∀ b, top22 L b → ∀ y ∈ ker (L b), val22 (joint22 b y) p = 0

/-- For a linear pencil the same pair tests the entire reverse fibre,
including all of its lower-rank specializations. -/
def ReversePairClaim : Prop :=
  ∀ {D I J : Type} [Fintype I] [Fintype J]
    (L : (D → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] (J → ℝ)), matPoly22 L →
    ∀ a (t : I → ℝ), Function.Injective (val22 (joint22 a t)) →
    ∃ x ∈ ker (L a), ∀ p : MvPolynomial (D ⊕ I) ℚ, val22 (joint22 a x) p = 0 →
      (∀ b, top22 L b → ∀ y ∈ ker (L b), val22 (joint22 b y) p = 0) ∧
      (∀ b, x ∈ ker (L b) → val22 (joint22 b x) p = 0)
end F22
