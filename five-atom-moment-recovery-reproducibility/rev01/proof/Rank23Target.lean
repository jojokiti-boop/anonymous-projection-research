import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace F23

/-- Any finite-dimensional linear observation of ambient derivations which
only depends on their restriction to L has rank at most trdeg_K L. -/
def RankClaim : Prop :=
  ∀ {K F U : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (L : IntermediateField K F) (T : Derivation K F F →ₗ[F] U),
    (∀ d, (∀ x : L, d (x : F) = 0) → T d = 0) →
    (Module.finrank F (LinearMap.range T) : Cardinal) ≤ Algebra.trdeg K L

end F23
