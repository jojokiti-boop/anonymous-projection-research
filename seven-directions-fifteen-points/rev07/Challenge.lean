import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Sort
namespace Challenge
abbrev Plane := ℝ × ℝ
noncomputable def readRow (r p : Plane) : ℝ := r.1 * p.1 + r.2 * p.2
def Same (r : Plane) (u v : Multiset Plane) : Prop :=
  ∀ z : ℝ, (u.map (readRow r)).count z = (v.map (readRow r)).count z
def Target (n : ℕ) : Prop :=
  ∀ rows : Fin 7 → Plane, ∃ u v : Multiset Plane,
    u.card = n ∧ v.card = n ∧ u ≠ v ∧ ∀ i, Same (rows i) u v
def Main : Prop := Target 15
def Padded : Prop := ∀ r : ℕ, Target (15+r)
def Sixteen : Prop := Target 16
theorem maps (r : Plane) (u v : Multiset Plane) :
    Same r u v ↔ u.map (readRow r) = v.map (readRow r) := Multiset.ext.symm
theorem sorted (r : Plane) (u v : Multiset Plane) :
    Same r u v ↔ (u.map (readRow r)).sort (· ≤ ·) = (v.map (readRow r)).sort (· ≤ ·) := by
  rw [maps]
  constructor
  · intro h; rw [h]
  · intro h
    simpa only [Multiset.sort_eq] using congrArg (fun xs : List ℝ => (↑xs : Multiset ℝ)) h
end Challenge
#print axioms Challenge.sorted
#print axioms Challenge.maps
namespace Challenge
def Common : Prop :=
  ∀ rows : Fin 7 → Plane, ∃ u v : Multiset Plane,
    u.card = 15 ∧ v.card = 15 ∧ ∀ w : Multiset Plane,
    (u+w).card = 15+w.card ∧ (v+w).card = 15+w.card ∧ u+w ≠ v+w ∧
    ∀ i, Same (rows i) (u+w) (v+w)
theorem extend (h : Main) : Common := by
  intro rows
  obtain ⟨u,v,a,b,c,d⟩ := h rows
  refine ⟨u,v,a,b,fun w => ⟨by rw [Multiset.card_add,a],by rw [Multiset.card_add,b],
    fun e => c (Multiset.ext.mpr (fun x => Nat.add_right_cancel (by simpa only [Multiset.count_add] using congrArg (Multiset.count x) e))),fun i => ?_⟩⟩
  rw [maps,Multiset.map_add,Multiset.map_add,(maps _ _ _).mp (d i)]
end Challenge
#print axioms Challenge.extend
