import SkewTarget
open LinearMap Module F18
namespace F19

variable {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W]

def slice (C : I → E →ₗ[K] W) (A : V →ₗ[K] E) (i : I) :=
  ker ((C i).comp A)

def trivialChanges (C : I → E →ₗ[K] W) (A : V →ₗ[K] E) (H : I → V) :
    ((V →ₗ[K] V) × (∀ i, slice C A i)) →ₗ[K] (I → V) where
  toFun z i := z.1 (H i) + (z.2 i).val
  map_add' := by intros; funext i; simp; abel
  map_smul' := by intros; funext i; simp [smul_add]

/-- No dual array, second solution, chosen motion or derivatives.
Cokernel data are slotwise functionals on the encoded equations.
If their common kernel on E lies in the image of A, the radical
is exactly the space of basis changes and slotwise slice changes. -/
def IncClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V),
    (∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (w : I → W →ₗ[K] K),
    (∀ i, C i (A (H i)) = 0) →
    (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
    (∀ z, (∀ i, w i (C i z) = 0) → z ∈ range A) →
    ∃ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
      (∀ F, Ω F F = 0) ∧ ker Ω = range (trivialChanges C A H) ∧
      Even (finrank K (range Ω))

end F19
