import Rows25Target
open Module MvPolynomial
noncomputable section
namespace F25

/-- The full nonzero minor pattern survives on both normalized prime arrays. -/
def keeps25 {k : ℕ} {K I : Type} [Field K] [Fintype I]
    (h : Fin k ⊕ Fin k → Fin k → K ⊕ I) : Prop :=
  ∀ (c : Fin k ⊕ Fin k → Fin 4 → Fin 8 → K)
    {J : Type} [Fintype J] [DecidableEq J]
    (row : J ↪ (Fin k ⊕ Fin k) × Fin 4) (col : J ↪ Fin 8 × Fin k)
    (p : I → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∀ {L : Type} [Field L] [Algebra K L] (a : I → L), (∀ i, a i ^ 5 = (p i : L)) →
    let M := block25 c h row col
    (∀ x, M.det.degreeOf x ≤ 4) ∧ ((M.map (aeval a)).det = 0 ↔ M.det = 0)

def DesignMinorClaim : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    Nat.Coprime 5 (finrank ℚ K) → ∀ k : ℕ,
    keeps25 (fullSlots25 K k) ∧ keeps25 (innerSlots25 K k)

end F25
