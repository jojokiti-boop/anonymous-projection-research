import Mathlib.RingTheory.Norm.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
open Module
noncomputable section
namespace F25

/-- Norm obstruction for ratios of prime products. No ramification
hypothesis, and the prime five itself is allowed in the list. -/
def FifthNormClaim : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    Nat.Coprime 5 (finrank ℚ K) →
    ∀ {I : Type} [Fintype I] (p : I → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∀ (e f : I → ℕ) (a : K), a ^ 5 * (∏ i, (p i : K) ^ f i) = (∏ i, (p i : K) ^ e i) →
    ∀ i, Nat.ModEq 5 (e i) (f i)

end F25
