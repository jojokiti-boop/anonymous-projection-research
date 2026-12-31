import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite replacement for integrating the two shifted threshold sums

The common mesh contains just the distinct values of w and u*w.
A zero-width interval needs no term. No injectivity of either list is assumed.
-/

namespace F6
open Finset

/-- Successive differences on a positive finite mesh, with initial endpoint zero. -/
theorem mesh (s : Finset ℝ) (hp : ∀ x ∈ s, 0 < x) :
    ∃ δ : ℝ → ℝ, (∀ x ∈ s, 0 ≤ δ x) ∧
      (∀ x ∈ s, (∑ z ∈ s, if z ≤ x then δ z else 0) = x) ∧
      (∀ a : ℝ, 0 ≤ a → (∀ x ∈ s, x ≤ a) → ∑ z ∈ s, δ z ≤ a) := by
  revert hp
  induction s using Finset.induction_on_max with
  | h0 =>
    intro _
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp
  | step a s hlt ih =>
    intro hp
    have ha := hp a (mem_insert_self a s)
    have han : a ∉ s := fun h => (hlt a h).false
    obtain ⟨d,hd,hs,hb⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    let δ := fun z : ℝ => if z = a then a - ∑ y ∈ s, d y else d z
    have hold (z : ℝ) (hz : z ∈ s) : δ z = d z := if_neg (hlt z hz).ne
    have htop : δ a = a - ∑ y ∈ s, d y := if_pos rfl
    have htotal : (∑ z ∈ insert a s, δ z) = a := by
      rw [sum_insert han, htop, sum_congr (s₁ := s) (s₂ := s) rfl hold, sub_add_cancel]
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rw [htop]
        exact sub_nonneg.mpr (hb _ ha.le (fun x hx => (hlt x hx).le))
      · rw [hold z hz]
        exact hd _ hz
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine Eq.trans (sum_congr rfl ?_) htotal
        intro z hz
        exact if_pos (by
          rcases mem_insert.mp hz with rfl | hz
          · exact le_rfl
          · exact (hlt z hz).le)
      · rw [sum_insert han, if_neg (hlt x hx).not_ge, zero_add]
        refine Eq.trans (sum_congr rfl ?_) (hs x hx)
        intro z hz
        rw [hold z hz]
    · intro y _ hy
      rw [htotal]
      exact hy a (mem_insert_self a s)

variable {ι : Type} [Fintype ι]

/-- Summing threshold inequalities exactly over the common finite mesh. -/
theorem layer {b D : ι → ℕ} {w : ι → ℝ} {u : ℝ}
    (hu : 0 < u) (hw : ∀ v, 0 < w v)
    (hr : ∀ z : ℝ, 0 < z →
      (∑ v, if z ≤ u*w v then (D v : ℝ) else 0) ≤
      (∑ v, if z ≤ w v then (b v : ℝ) else 0) +
      (∑ v, if z ≤ u*w v then (b v : ℝ) else 0)) :
    0 ≤ ∑ v, ((b v : ℝ) - (u/(1+u)) * (D v : ℝ)) * w v := by
  let s := univ.image w ∪ univ.image (fun v => u * w v)
  have hs (z : ℝ) (hz : z ∈ s) : 0 < z := by
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact hw v
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact mul_pos hu (hw v)
  obtain ⟨δ,hδ,hmesh,_⟩ := mesh s hs
  have hw' (v : ι) : w v ∈ s :=
    mem_union_left _ (mem_image_of_mem w (mem_univ v))
  have hu' (v : ι) : u*w v ∈ s :=
    mem_union_right _ (mem_image_of_mem (fun i => u*w i) (mem_univ v))
  have integrate (a : ι → ℕ) (f : ι → ℝ) (hf : ∀ i, f i ∈ s) :
      (∑ z ∈ s, (∑ v, if z ≤ f v then (a v : ℝ) else 0) * δ z) =
        ∑ v, (a v : ℝ) * f v := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro v _
    refine Eq.trans ?_ (congrArg (fun t => (a v : ℝ) * t) (hmesh (f v) (hf v)))
    simp only [mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  have h := sum_le_sum (s := s) (fun z hz => mul_le_mul_of_nonneg_right
      (hr z (hs z hz)) (hδ z hz))
  simp_rw [add_mul, sum_add_distrib] at h
  rw [integrate D _ hu', integrate b _ hw', integrate b _ hu'] at h
  have h1 : 0 < 1+u := by positivity
  apply nonneg_of_mul_nonneg_right _ h1
  rw [mul_sum]
  rw [← sum_add_distrib] at h
  have h' := sub_nonneg.mpr h
  rw [← sum_sub_distrib] at h'
  refine le_trans h' (le_of_eq (sum_congr rfl ?_))
  intro i _
  field_simp

end F6
