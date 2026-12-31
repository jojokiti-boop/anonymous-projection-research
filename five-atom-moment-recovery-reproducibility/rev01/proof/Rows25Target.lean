import Pivot25Target
open Module MvPolynomial
noncomputable section
namespace F25

/-- Constants include both the identity entries and normalized boundary ones.
A variable may be reused inside one probe but never across two probes. -/
def localRows25 {k : ℕ} {K I : Type} (h : Fin k ⊕ Fin k → Fin k → K ⊕ I) : Prop :=
  ∀ (x : I) i j i' j', h i j = .inr x → h i' j' = .inr x → i = i'

/-- The selected square block of the polynomial incidence matrix.
The first index of a row is a probe and its second a cut equation.
The column labels are coordinates of the unknown linear map. -/
def block25 {k : ℕ} {K I J : Type} [Field K]
    (c : Fin k ⊕ Fin k → Fin 4 → Fin 8 → K)
    (h : Fin k ⊕ Fin k → Fin k → K ⊕ I)
    (row : J ↪ (Fin k ⊕ Fin k) × Fin 4) (col : J ↪ Fin 8 × Fin k) :
    Matrix J J (MvPolynomial I K) := fun i j =>
  C (c (row i).1 (row i).2 (col j).1) *
    Sum.elim C X (h (row i).1 (col j).2)

/-- These are precisely the two row conditions of PivotClaim. -/
def RowsClaim : Prop :=
  ∀ {k : ℕ} {K I J : Type} [Field K] [Fintype J]
    (c : Fin k ⊕ Fin k → Fin 4 → Fin 8 → K)
    (h : Fin k ⊕ Fin k → Fin k → K ⊕ I), localRows25 h →
    ∀ (row : J ↪ (Fin k ⊕ Fin k) × Fin 4) (col : J ↪ Fin 8 × Fin k),
    let M := block25 c h row col
    (∀ x i j, (M i j).degreeOf x ≤ 1) ∧
    (∀ x, ∃ s : Finset J, s.card ≤ 4 ∧ ∀ i ∉ s, ∀ j, (M i j).degreeOf x = 0)

/-- Slot names for the two charts, with zero-based boundary index.
No positive dimension assumption is needed for the combinatorics. -/
abbrev Inner25 (k : ℕ) := {i : Fin k // i.val ≠ 0}

def fullSlots25 (K : Type) [Field K] (k : ℕ) :
    Fin k ⊕ Fin k → Fin k → K ⊕ (Fin k × Fin k)
  | .inl i, j => .inl (if i = j then 1 else 0)
  | .inr i, j => .inr (i,j)

def innerSlots25 (K : Type) [Field K] (k : ℕ) :
    Fin k ⊕ Fin k → Fin k → K ⊕ (Inner25 k × Inner25 k)
  | .inl i, j => .inl (if i = j then 1 else 0)
  | .inr i, j => if w : i.val ≠ 0 ∧ j.val ≠ 0 then
      .inr (⟨i,w.1⟩,⟨j,w.2⟩) else .inl 1

def RowChartsClaim : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    localRows25 (fullSlots25 K k) ∧ localRows25 (innerSlots25 K k)

end F25
