import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
open Module LinearMap
namespace F23

/-- Prescribe values on any independent family, even an infinite one. -/
def PrescribeClaim : Prop :=
  ∀ {K F J : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (x : J → F), AlgebraicIndependent K x →
      ∀ u : J → F, ∃ d : Derivation K F F, ∀ j, d (x j) = u j

/-- A bound on the actual field transcendence degree. -/
def FieldClaim : Prop :=
  ∀ {K F U : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (L : IntermediateField K F) (T : Derivation K F F →ₗ[F] U),
    (∀ d, T d = 0 → ∀ x : L, d (x : F) = 0) →
    Algebra.trdeg K L ≤ (finrank F (range T) : Cardinal)
end F23
