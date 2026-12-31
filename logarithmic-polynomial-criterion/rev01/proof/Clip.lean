import Gain
namespace F6
open Finset
set_option maxHeartbeats 600000
variable {ι : Type} [Fintype ι]

/-- Summing threshold inequalities exactly over the common finite mesh. -/
theorem clipped {b D : ι → ℕ} {w : ι → ℝ} {u : ℝ}
    (i : ι) (hu : 0 < u) (hw : ∀ v, 0 < w v)
    (h1 : ∀ v, w v ≤ 1)
    (hr : ∀ z : ℝ, 0 < z →
      (∑ v, if z ≤ u*w v then (D v : ℝ) else 0) ≤
      (∑ v, if z ≤ w v then (b v : ℝ) else 0) +
      (∑ v, if z ≤ u*w v then (b v : ℝ) else 0)) :
    (b i : ℝ)*(w i-u) ≤ (1+u) * ∑ v, ((b v : ℝ) - (u/(1+u)) * (D v : ℝ)) * w v := by
  let t := fun v => min (w v) u
  let s := univ.image t ∪ univ.image (fun v => u * w v)
  have hs (z : ℝ) (hz : z ∈ s) : 0 < z := by
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact lt_min (hw v) hu
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact mul_pos hu (hw v)
  obtain ⟨δ,hδ,hmesh,_⟩ := mesh s hs
  have hw' (v : ι) : t v ∈ s :=
    mem_union_left _ (mem_image_of_mem t (mem_univ v))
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

  have hclip (z : ℝ) (hz : z ∈ s) :
      (∑ v, if z ≤ u*w v then (D v : ℝ) else 0) ≤
      (∑ v, if z ≤ t v then (b v : ℝ) else 0) +
      (∑ v, if z ≤ u*w v then (b v : ℝ) else 0) := by
    have hzu : z ≤ u := by
      rcases mem_union.mp hz with hh | hh <;> obtain ⟨v,_,rfl⟩ := mem_image.mp hh
      · exact min_le_right _ _
      · exact mul_le_of_le_one_right hu.le (h1 v)
    simpa [t,le_min_iff,hzu] using hr z (hs z hz)
  have h := sum_le_sum (s:=s) (fun z hz => mul_le_mul_of_nonneg_right (hclip z hz) (hδ z hz))
  simp_rw [add_mul, sum_add_distrib] at h
  rw [integrate D _ hu', integrate b _ hw', integrate b _ hu'] at h
  have hf : (1+u)*(∑ v, ((b v : ℝ) - (u/(1+u)) * (D v : ℝ)) * w v) =
      (∑ v, (b v:ℝ)*w v) + (∑ v, (b v:ℝ)*(u*w v)) - (∑ v, (D v:ℝ)*(u*w v)) := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro v _
    have : 0 < 1+u := by positivity
    field_simp
  have hg : (b i:ℝ)*(w i-u) ≤ ∑ v, ((b v:ℝ)*w v-(b v:ℝ)*t v) := by
    refine le_trans ?_ (single_le_sum (f:=fun v => (b v:ℝ)*w v - (b v:ℝ)*t v)
      (fun v _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))) (mem_univ i))
    rw [mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _
  rw [sum_sub_distrib] at hg
  rw [hf]
  linarith
end F6
