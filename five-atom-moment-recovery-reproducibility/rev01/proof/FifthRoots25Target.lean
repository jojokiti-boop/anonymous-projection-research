import FifthNorm25Target
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
open Module MvPolynomial
noncomputable section
namespace F25

/-- Nonvanishing for every choice of fifth roots in any extension.
The partial degree bound is on the polynomial under test. -/
def FifthRootsClaim : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    Nat.Coprime 5 (finrank ℚ K) →
    ∀ {I : Type} [Fintype I] (p : I → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∀ {L : Type} [Field L] [Algebra K L] (a : I → L), (∀ i, a i ^ 5 = (p i : L)) →
    ∀ P : MvPolynomial I K, P ≠ 0 → (∀ i, P.degreeOf i ≤ 4) → aeval a P ≠ 0

end F25
