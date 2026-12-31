import Weights
import GaleTarget
open Module LinearMap F18
noncomputable section
namespace F19

abbrev Labels := Fin 5 ⊕ Fin 5
abbrev Tag := Labels → Labels
abbrev Values := Labels → ℝ

def budget (w : Masses 5) (p : Tag) : Prop :=
  ∀ l, (∑ i, if p (.inl i) = l then w.1 i else 0) =
       (∑ i, if p (.inr i) = l then w.2 i else 0)

def encoder (p : Tag) : Values →ₗ[ℝ] Values where
  toFun z i := z i - z (p i)
  map_add' := by intros; funext i; simp; abel
  map_smul' := by intros; funext i; simp [mul_sub]

def sites {k : ℕ} (A : (Fin k → ℝ) →ₗ[ℝ] Values) (s : Fin 5 → Labels)
    (i : Fin 5) (a : Fin k) : ℝ := A (Pi.single a 1) (s i)

/-- One finite test family before dimension and directions.
The RHS tests the actual uncentered matrices on the entire kernels
of a finite list of linear incidence operators, without assuming
any report equalities or genericity on the RHS. -/
def ReportsClaim : Prop :=
  ∀ D : Set (Masses 5), ∃ T : Finset (Masses 5), (↑T : Set _) ⊆ D ∧
    ∀ (k m : ℕ) (H : Fin m → Fin k → ℝ),
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ D,
        agree w (reports H X) (reports H Y) → moments w X Y) ↔
      (∀ w ∈ T, ∀ p : Fin m → Tag, (∀ j, budget w (p j)) →
        ∀ A ∈ ker (incidence (fun j => encoder (p j)) H),
        moments w (sites A Sum.inl) (sites A Sum.inr))

/-- Positive measures of support size ≤ 5 in the padded-label model. -/
def PaddedClaim : Prop :=
  ∃ T : Finset (Masses 5), (↑T : Set _) ⊆ nonnegative 5 ∧
    ∀ (k : ℕ) (H : Fin (2*k) → Fin k → ℝ),
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ nonnegative 5,
        agree w (reports H X) (reports H Y) → moments w X Y) ↔
      (∀ w ∈ T, ∀ p : Fin (2*k) → Tag, (∀ j, budget w (p j)) →
        ∀ A ∈ ker (incidence (fun j => encoder (p j)) H),
        moments w (sites A Sum.inl) (sites A Sum.inr))
end F19
