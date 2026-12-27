import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The combinatorial part of the row-erasure argument. The hypotheses
below are explicit. These results do not by themselves prove that
polynomial ranks satisfy the loss and gain inequalities.
-/

namespace Erasure
noncomputable section
open Finset

abbrev State (m : ℕ) := Finset (Fin m)

/-- h is the generic rank and c the specialization rank, both indexed by
the set of erased constraints and by degree level. -/
structure Data (m d N : ℕ) where
  h : State m → ℕ → ℝ
  c : State m → ℕ → Fin m → ℝ
  unit : ∀ E, 1 ≤ h E 0
  cap : ∀ E j, h E j ≤ N
  nonneg : ∀ E j, 0 ≤ h E j
  loss : ∀ E j, ∑ i ∈ Eᶜ, (h E j - c E j i) ≤ (d:ℝ)*j*h E j
  mono : ∀ E j i, i ∉ E → c E j i ≤ c E (j+1) i
  gain : ∀ E j i, i ∉ E → c E (j+1) i + c E j i ≤ h (insert i E) (j+1)

variable {m d N : ℕ}

theorem card_left (E : State m) : Eᶜ.card = m-E.card := by
  rw [card_compl,Fintype.card_fin]

def factor (m d b : ℕ) : ℝ := 2*(1-(d:ℝ)*b/((m-b:ℕ):ℝ))

theorem remaining (D : Data m d N) (E : State m) (j : ℕ) :
    (((m-E.card:ℕ):ℝ)-(d:ℝ)*j) * D.h E j ≤ ∑ i ∈ Eᶜ, D.c E j i := by
  have g := D.loss E j
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_left] at g
  linarith

theorem greedy_step (D : Data m d N) (E : State m) (lt : E.card < m) :
    ∃ i ∉ E, factor m d E.card * D.h E E.card ≤ D.h (insert i E) (E.card+1) := by
  have p : 0 < m-E.card := Nat.sub_pos_of_lt lt
  have pos : 0 < ((m-E.card:ℕ):ℝ) := by exact_mod_cast p
  obtain ⟨i,hi,top⟩ := exists_max_image Eᶜ (D.c E E.card)
    (card_pos.mp (by rw [card_left];exact p))
  have s := (remaining D E E.card).trans (sum_le_sum top)
  rw [sum_const,nsmul_eq_mul,card_left] at s
  have g := mem_compl.mp hi
  refine ⟨i,g,le_trans ?_ (D.gain _ _ _ g)⟩
  have mm := D.mono E E.card i g
  have bound : (1-(d:ℝ)*E.card/((m-E.card:ℕ):ℝ)) * D.h E E.card ≤ D.c E E.card i := by
    field_simp
    nlinarith
  unfold factor
  linarith

/-- A single adaptive deletion order suffices for the diagonal bound. -/
theorem greedy_path (D : Data m d N) (a : ℕ) (ha : a ≤ m)
    (good : ∀ b < a, 0 ≤ factor m d b) :
    ∃ E : State m, E.card = a ∧
      ∏ b ∈ range a, factor m d b ≤ D.h E a := by
  induction a with
  | zero => exact ⟨∅,rfl,by simpa using D.unit ∅⟩
  | succ a ih =>
    obtain ⟨E,sz,h⟩ := ih (by omega) (fun b hb => good b (by omega))
    obtain ⟨i,hi,lo⟩ := greedy_step D E (by omega)
    rw [sz] at lo
    refine ⟨insert i E,by rw [card_insert_of_notMem hi,sz],?_⟩
    rw [prod_range_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left h (good _ (Nat.lt_succ_self a))).trans lo

theorem greedy (D : Data m d N) (a : ℕ) (ha : a ≤ m)
    (good : ∀ b < a, 0 ≤ factor m d b) :
    ∏ b ∈ range a, factor m d b ≤ (N:ℝ) := by
  obtain ⟨E,_,h⟩ := greedy_path D a ha good
  exact h.trans (D.cap E a)

/-- The integral cutoff permits any nonnegative a with (4d+1)(a-1)<m
as well as the slightly larger endpoint where equality holds and a≤m. -/
theorem exponential (D : Data m d N) (a : ℕ) (ha : a ≤ m)
    (bound : (4*d+1)*(a-1) ≤ m) : (3/2 : ℝ)^a ≤ N := by
  have low (b : ℕ) (hb : b < a) : (3/2:ℝ) ≤ factor m d b := by
    have h := (Nat.mul_le_mul_left (4*d+1) (show b ≤ a-1 by omega)).trans bound
    rw [add_mul,one_mul] at h
    have t : 4*d*b ≤ m-b := by omega
    have s : (4:ℝ)*d*b ≤ ((m-b:ℕ):ℝ) := by exact_mod_cast t
    have p : 0 < ((m-b:ℕ):ℝ) := by exact_mod_cast (show 0 < m-b by omega)
    unfold factor
    field_simp
    linarith
  apply le_trans _ (greedy D a ha (fun b hb => le_trans (by norm_num) (low b hb)))
  rw [← card_range a,← prod_const]
  simp only [card_range]
  exact Finset.prod_le_prod (fun _ _ => by norm_num) (fun b h => low b (mem_range.mp h))

theorem floor_bound (D : Data m d N) : (3/2 : ℝ)^(m/(4*d+1)) ≤ N := by
  have hi := Nat.mul_div_le m (4*d+1)
  apply exponential D
  · exact Nat.div_le_self _ _
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi

end
end Erasure
