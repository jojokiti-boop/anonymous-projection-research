import Inc
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module LinearMap F18 F19
namespace F22

variable {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W]

/-- Maps from the image S to its ambient quotient, preserving each
intersection to first order. The test uses the whole subspace S ∩ ker Cᵢ,
including at any slot where the observed column vanishes. -/
def tangent22 (C : I → E →ₗ[K] W) (S : Submodule K E) :
    Submodule K (S →ₗ[K] (E ⧸ S)) where
  carrier := {g | ∀ i (x : S), C i x.val = 0 → g x ∈ (ker (C i)).map S.mkQ}
  zero_mem' := by intro i x _; exact Submodule.zero_mem _
  add_mem' := by
    intro g h a b i x e
    exact Submodule.add_mem _ (a i x e) (b i x e)
  smul_mem' := by
    intro c g a i x e
    exact Submodule.smul_mem _ c (a i x e)

/-- The criterion for the radical, phrased in terms of lifts into S. -/
def imageRad22 (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E)
    (Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K) : Prop :=
  ∀ F, F ∈ ker Ω ↔ ∃ Y : V →ₗ[K] E, (∀ v, Y v ∈ range A) ∧
    ∀ i, C i (Y (H i)) = C i (A (F i))

/-- Use arbitrary representatives for a quotient-valued map. -/
def represents22 (C : I → E →ₗ[K] W) (A : V →ₗ[K] E)
    (g : tangent22 C (range A)) (Y : V →ₗ[K] E) : Prop :=
  ∀ v, (range A).mkQ (Y v) = g.val (A.rangeRestrict v)

/-- The tangent map is injective into the image of the alternating form.
It agrees with evaluation on any representative of the quotient map. -/
def tangentBound22 [FiniteDimensional K V] [FiniteDimensional K E] [Fintype I]
    (C : I → E →ₗ[K] W) (A : V →ₗ[K] E) (w : I → W →ₗ[K] K)
    (Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K) : Prop :=
  ∃ Γ : tangent22 C (range A) →ₗ[K] ((I → V) →ₗ[K] K),
    Function.Injective Γ ∧ range Γ ≤ range Ω ∧
    (∀ g, ∃ Y, represents22 C A g Y) ∧
    (∀ g Y, represents22 C A g Y → ∀ F, Γ g F = ∑ i, w i (C i (Y (F i)))) ∧
    finrank K (tangent22 C (range A)) ≤ finrank K (range Ω)

/-- A purely linear bound applicable to any alternating form with the
displayed radical, e.g. one constructed in Image22. -/
def TangentClaim : Prop :=
  ∀ {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E) (w : I → W →ₗ[K] K),
    (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
    (∀ z, z ∈ range A ↔ ∀ i, w i (C i z) = 0) →
    ∀ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
      (∀ F, Ω F F = 0) → imageRad22 C H A Ω → tangentBound22 C A w Ω

/-- At maximum incidence rank the radical, the alternating form and the
injection require no first-order assumption and no injectivity of A. -/
def TangentMaxClaim : Prop :=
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
    ∃ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
      (∀ F, ∃ Y, incidence C H Y = incidence C F A) ∧
      (∀ F Y, incidence C H Y = incidence C F A → ∀ R, Ω F R = ∑ i, w i (C i (Y (R i)))) ∧
      (∀ F, Ω F F = 0) ∧ imageRad22 C H A Ω ∧ Even (finrank K (range Ω)) ∧
      tangentBound22 C A w Ω
end F22
