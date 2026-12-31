import FifthRoots25Target
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Module MvPolynomial
noncomputable section
namespace F25

/-- A partial degree bound for one indeterminate and any chosen set
of rows containing its support. No nonsingularity assumption. -/
def PivotDegreeClaim : Prop :=
  ∀ {R I J : Type} [CommRing R] [Fintype J] [DecidableEq J]
    (M : Matrix J J (MvPolynomial I R)) (x : I) (s : Finset J),
    (∀ i j, (M i j).degreeOf x ≤ 1) →
    (∀ i ∉ s, ∀ j, (M i j).degreeOf x = 0) →
    M.det.degreeOf x ≤ s.card

/-- A nonzero square minor survives entrywise fifth-root specialization
when each indeterminate occurs affinely in at most four rows. -/
def PivotClaim : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    Nat.Coprime 5 (finrank ℚ K) →
    ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix J J (MvPolynomial I K)),
    (∀ x i j, (M i j).degreeOf x ≤ 1) →
    (∀ x, ∃ s : Finset J, s.card ≤ 4 ∧ ∀ i ∉ s, ∀ j, (M i j).degreeOf x = 0) →
    (∀ x, M.det.degreeOf x ≤ 4) ∧
    (M.det ≠ 0 → ∀ p : I → ℕ, (∀ i, (p i).Prime) → Function.Injective p →
      ∀ {L : Type} [Field L] [Algebra K L] (a : I → L), (∀ i, a i ^ 5 = (p i : L)) →
      (M.map (aeval a)).det ≠ 0)

end F25
