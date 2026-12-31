import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset

noncomputable section
open scoped Classical
namespace F18

abbrev Masses (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
abbrev Block (n : ℕ) := Set (Fin n) × Set (Fin n)

def balanced {n} (w : Masses n) (B : Block n) : Prop :=
  (∑ i, if i ∈ B.1 then w.1 i else 0) =
  (∑ i, if i ∈ B.2 then w.2 i else 0)

/-- Two arbitrary scalar tables with ties. -/
def agree {n m : ℕ} (w : Masses n) (X Y : Fin m → Fin n → ℝ) : Prop :=
  ∀ j t, (∑ i, if X j i = t then w.1 i else 0) =
    (∑ i, if Y j i = t then w.2 i else 0)

def equalSum {n} (w : Masses n) (u v : Fin n → ℝ) : Prop :=
  (∑ i, w.1 i * u i) = ∑ i, w.2 i * v i

/-- One finite menu for all numbers of reports, positions and tests.
The admissible class can impose strict positivity or normalization. -/
def MenuClaim : Prop :=
  ∀ (n : ℕ) (D : Set (Masses n)), ∃ T : Finset (Masses n), (↑T : Set _) ⊆ D ∧
    ∀ (m : ℕ) (X Y : Fin m → Fin n → ℝ) (u v : Fin n → ℝ),
    (∀ w ∈ D, agree w X Y → equalSum w u v) ↔
    (∀ w ∈ T, agree w X Y → equalSum w u v)

def nonnegative (n : ℕ) : Set (Masses n) :=
  {w | (∀ i, 0 ≤ w.1 i) ∧ (∀ i, 0 ≤ w.2 i)}

def reports {n k m : ℕ} (H : Fin m → Fin k → ℝ) (X : Fin n → Fin k → ℝ)
    (j : Fin m) (i : Fin n) := ∑ a, H j a * X i a

def moments {n k : ℕ} (w : Masses n) (X Y : Fin n → Fin k → ℝ) : Prop :=
  ∀ a b, equalSum w (fun i => X i a * X i b) (fun i => Y i a * Y i b)

/-- Five positions on each side, allowing zero weight for padding. -/
def FiveMenuClaim : Prop :=
  ∃ T : Finset (Masses 5), (↑T : Set _) ⊆ nonnegative 5 ∧
    ∀ (k : ℕ) (H : Fin (2*k) → Fin k → ℝ),
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ nonnegative 5,
        agree w (reports H X) (reports H Y) → moments w X Y) ↔
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ T,
        agree w (reports H X) (reports H Y) → moments w X Y)

/-- Preserve every position, direction and the failing matrix entry. -/
def WitnessClaim : Prop :=
  ∀ (n : ℕ) (D : Set (Masses n)), ∃ T : Finset (Masses n), (↑T : Set _) ⊆ D ∧
    ∀ (k m : ℕ) (H : Fin m → Fin k → ℝ) (X Y : Fin n → Fin k → ℝ)
      (a b : Fin k) (w : Masses n), w ∈ D →
      agree w (reports H X) (reports H Y) →
      ¬equalSum w (fun i => X i a * X i b) (fun i => Y i a * Y i b) →
      ∃ z ∈ T, agree z (reports H X) (reports H Y) ∧
        ¬equalSum z (fun i => X i a * X i b) (fun i => Y i a * Y i b)

end F18
