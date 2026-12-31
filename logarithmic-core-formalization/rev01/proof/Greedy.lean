import Layer
import Slope

/-!
# Greedy prefix dominance implies branch minimization

The finite mesh consists of the positive scores of all columns selected
by either list of exponents. Threshold counts include the whole boundary
level, even if many columns have identical scores.
-/

noncomputable section
namespace F6
open Finset
variable {ι : Type} [Fintype ι]

def hits (k : ℕ) (D b : ι → ℕ) (t z : ℝ) : ℝ :=
  ∑ v, ∑ j ∈ range (b v),
    if z ≤ t^j * (1+t^k)^(-(D v:ℝ)/(k:ℝ)) then (1:ℝ) else 0

theorem prefix_cost (t y : ℝ) (n : ℕ) :
    (1 - t) * (∑ j ∈ range n, t^j * y) = y - t^n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

theorem greedy {k : ℕ} {D b c : ι → ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hr : ∀ z : ℝ, 0 < z → hits k D c t z ≤ hits k D b t z) :
    branch k D b t ≤ branch k D c t := by
  let y (v : ι) := (1+t^k)^(-(D v:ℝ)/(k:ℝ))
  let w (v : ι) (j : ℕ) := t^j * y v
  let s : Finset ℝ := univ.biUnion (fun v => (range (max (b v) (c v))).image (w v))
  have hs (z : ℝ) (hz : z ∈ s) : 0 < z := by
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mul_pos (pow_pos ht j) (Real.rpow_pos_of_pos (add_pos zero_lt_one (pow_pos ht k)) _)
  obtain ⟨δ,hδ,hmesh,_⟩ := mesh s hs
  have integrate (a : ι → ℕ) (ha : ∀ v, a v ≤ max (b v) (c v)) :
      (1-t) * (∑ z ∈ s, hits k D a t z * δ z) = (∑ v, y v) - branch k D a t := by
    have hcost :
        (∑ z ∈ s, hits k D a t z * δ z) = ∑ v, ∑ j ∈ range (a v), w v j := by
      unfold hits
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro v _
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j hj
      have hmem : w v j ∈ s := mem_biUnion.mpr
        ⟨v,mem_univ v,mem_image_of_mem (w v) (mem_range.mpr ((mem_range.mp hj).trans_le (ha v)))⟩
      refine Eq.trans ?_ (hmesh (w v j) hmem)
      simp only [ite_mul, one_mul, zero_mul, w, y]
    rw [hcost, mul_sum]
    unfold branch
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun v _ => prefix_cost t (y v) (a v))
  have h := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := s) (fun z hz => mul_le_mul_of_nonneg_right (hr z (hs z hz)) (hδ z hz)))
    (sub_nonneg.mpr ht1.le)
  rw [integrate c (fun _ => le_max_right _ _), integrate b (fun _ => le_max_left _ _)] at h
  exact (sub_le_sub_iff_left _).mp h

end F6
