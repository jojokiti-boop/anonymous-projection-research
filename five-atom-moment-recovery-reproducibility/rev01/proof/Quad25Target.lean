import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Nat.GCD.Basic
open Module
noncomputable section
namespace F25

/-- Degree bound for simultaneous quadratic adjunction over any base field.
Repeated generators and zero radicands are allowed. -/
def SquareTowerClaim : Prop :=
  ∀ {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] (r : I → L),
    (∀ i, ∃ c : K, r i ^ 2 = algebraMap K L c) →
    let E := IntermediateField.adjoin K (Set.range r)
    FiniteDimensional K E ∧ finrank K E ∣ 2 ^ Fintype.card I

/-- The number-field input to simultaneous completion and the
fifth-root argument. No assumption on the ambient extension degree. -/
def QuadClaim : Prop :=
  ∀ {L I : Type} [Field L] [Algebra ℚ L] [Fintype I] (r : I → L),
    (∀ i, ∃ c : ℚ, r i ^ 2 = algebraMap ℚ L c) →
    let E := IntermediateField.adjoin ℚ (Set.range r)
    FiniteDimensional ℚ E ∧ finrank ℚ E ∣ 2 ^ Fintype.card I ∧
      Nat.Coprime 5 (finrank ℚ E)

end F25
