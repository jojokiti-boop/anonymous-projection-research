import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/- F18. Rank, lifting, and orthogonality for incidence systems.
   The coefficient field need only be infinite. -/
open Module LinearMap
namespace F18

/-- A rank-maximal member of a pencil sends transverse kernel
variations into its image. -/
def PencilClaim : Prop :=
  ∀ {K X W : Type} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (P Q : X →ₗ[K] W),
    (∀ t : K, finrank K (range (t • P - Q)) ≤ finrank K (range P)) →
    ∀ x, P x = 0 → Q x ∈ range P

variable {K V E W I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]

/-- C i can be any constraint encoder, with admissible subspace ker (C i).
Different equation counts can be padded with zeros. -/
def incidence (C : I → E →ₗ[K] W) (H : I → V) :
    (V →ₗ[K] E) →ₗ[K] (I → W) where
  toFun A i := C i (A (H i))
  map_add' A B := by ext i; simp
  map_smul' c A := by ext i; simp

/-- At a rank maximum over all data, *every* independent variation of
the columns admits a lift for each solution, with fixed encoders. -/
def LiftClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
    [Fintype I] [FiniteDimensional K W] (C : I → E →ₗ[K] W) (H : I → V),
    (∀ L : I → V, finrank K (range (incidence C L)) ≤
      finrank K (range (incidence C H))) →
    ∀ A : V →ₗ[K] E, (∀ i, C i (A (H i)) = 0) →
    ∀ L : I → V, ∃ B : V →ₗ[K] E, ∀ i, C i (B (H i) - A (L i)) = 0

/-- Every tuple of covectors vanishing on the respective constraint
spaces and summing to zero on evaluations annihilates the entire image
of every solution, at each label separately. -/
def CokernelClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
    [Fintype I] [FiniteDimensional K W] (C : I → E →ₗ[K] W) (H : I → V),
    (∀ L : I → V, finrank K (range (incidence C L)) ≤
      finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (w : I → E →ₗ[K] K),
    (∀ i, C i (A (H i)) = 0) →
    (∀ i z, C i z = 0 → w i z = 0) →
    (∀ B : V →ₗ[K] E, ∑ i, w i (B (H i)) = 0) →
    ∀ i v, w i (A v) = 0

/-- The Gale hypotheses use only spanning and row orthogonality.
Nothing requires the encoders' kernels to be self-orthogonal. -/
def GaleClaim : Prop :=
  ∀ {K V U E W I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
    [Fintype I] [FiniteDimensional K W] (C : I → E →ₗ[K] W) (H : I → V) (J : I → U),
    (∀ L : I → V, finrank K (range (incidence C L)) ≤
      finrank K (range (incidence C H))) →
    (∀ f : V →ₗ[K] K, ∑ i, f (H i) • J i = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    ∀ (b : E →ₗ[K] E →ₗ[K] K) (A : V →ₗ[K] E) (D : U →ₗ[K] E),
    (∀ i, C i (A (H i)) = 0) →
    (∀ i z, C i z = 0 → b z (D (J i)) = 0) →
    ∀ v u, b (A v) (D u) = 0

end F18
