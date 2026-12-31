import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
open Module LinearMap
noncomputable section
namespace F19
variable {K X W H : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]

/-- Affine-linear change of coordinates, equal to the identity at the base. -/
def chartMap (P : H →ₗ[K] X →ₗ[K] W) (a : H) (R : W →ₗ[K] X) (h : H) : X →ₗ[K] X :=
  LinearMap.id - R.comp (P a - P h)

/-- Rational inverse in a fixed basis, specified by the cofactor formula. -/
def adjInv [FiniteDimensional K X] (T : X →ₗ[K] X) : X →ₗ[K] X :=
  let m := LinearMap.toMatrixAlgEquiv (Module.finBasis K X)
  (LinearMap.det T)⁻¹ • m.symm (m T).adjugate

def kernelChart [FiniteDimensional K X] (P : H →ₗ[K] X →ₗ[K] W) (a : H)
    (R : W →ₗ[K] X) : Prop :=
  (∀ x, P a (R (P a x)) = P a x) ∧
  LinearMap.det (chartMap P a R a) = 1 ∧
  ∀ h, LinearMap.det (chartMap P a R h) ≠ 0 →
    (∀ b, finrank K (range (P b)) ≤ finrank K (range (P h))) ∧
    (∀ x, P a x = 0 → P h (adjInv (chartMap P a R h) x) = 0 ∧
      chartMap P a R h (adjInv (chartMap P a R h) x) = x) ∧
    (∀ y, P h y = 0 → P a (chartMap P a R h y) = 0 ∧
      adjInv (chartMap P a R h) (chartMap P a R h y) = y)

/-- A chart centred at every rank maximum. -/
def ChartAtClaim : Prop :=
  ∀ {K X W H : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] (P : H →ₗ[K] X →ₗ[K] W) (a : H),
    (∀ b, finrank K (range (P b)) ≤ finrank K (range (P a))) →
      ∃ R, kernelChart P a R

/-- Unconditional existence of a nonempty determinant chart. -/
def ChartClaim : Prop :=
  ∀ {K X W H : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] (P : H →ₗ[K] X →ₗ[K] W),
    ∃ a R, kernelChart P a R
end F19
