import Quad25Target
import Reflect25Target
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.SMul
open Module LinearMap
noncomputable section
namespace F25

/-- The field is chosen from the two rational lists of lengths before
the spaces, paired vectors or partitions. The forms are supplied in
orthogonal frames with those squared lengths. -/
def CompletionClaim : Prop :=
  ∀ {I : Type} [Fintype I] (a b : I → ℚ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    ∃ K : IntermediateField ℚ ℝ,
      (∃ r : I → ℝ, (∀ i, r i ^ 2 = ((a i / b i : ℚ) : ℝ)) ∧
        K = IntermediateField.adjoin ℚ (Set.range r)) ∧
      FiniteDimensional ℚ K ∧ finrank ℚ K ∣ 2 ^ Fintype.card I ∧
      Nat.Coprime 5 (finrank ℚ K) ∧
      ∀ {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
        (p : V →ₗ[K] Dual K V) (q : W →ₗ[K] Dual K W)
        (e : Basis I K V) (g : Basis I K W),
        (∀ i j, i ≠ j → p (e i) (e j) = 0) → (∀ i j, i ≠ j → q (g i) (g j) = 0) →
        (∀ i, p (e i) (e i) = (a i : K)) → (∀ i, q (g i) (g i) = (b i : K)) →
        (∀ u v, q u v = q v u) → (∀ u, q u u = 0 → u = 0) →
        ∀ {J : Type} [Fintype J] (x : J → V) (y : J → W),
          (∀ i j, p (x i) (x j) = q (y i) (y j)) →
          ∃ f : V ≃ₗ[K] W, (∀ u v, q (f u) (f v) = p u v) ∧ ∀ i, f (x i) = y i

end F25
