import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open LinearMap Module
namespace F18

/-- If a separating family of functionals C descends through f and is
skew after pullback, then all motions in the target occur and its
dimension is even. The hypotheses do not require a surjection f. -/
def ParityClaim : Prop :=
  ∀ {K V W : Type} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (C : V →ₗ[K] W →ₗ[K] K),
    ker f ≤ ker C →
    (∀ g, (∀ x, C x g = 0) → g = 0) →
    (∀ x y, C x (f y) + C y (f x) = 0) →
    Function.Surjective f ∧ Even (finrank K W)

end F18
