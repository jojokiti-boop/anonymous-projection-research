import Kraft

/-! Restart the scores at a positive parameter a. -/
noncomputable section
namespace F6.Restart
open Finset
variable {ι : Type} [Fintype ι]

def count (y : ι → ℝ) (b : ι → ℕ) (t z : ℝ) : ℝ :=
  ∑ v, ∑ j ∈ range (b v), if z ≤ t^j * y v then (1:ℝ) else 0

def value (y : ι → ℝ) (b : ι → ℕ) (t : ℝ) : ℝ := ∑ v, t^b v * y v

theorem prefix_min {y : ι → ℝ} (hy : ∀ v, 0 < y v) {b c : ι → ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hr : ∀ z : ℝ, 0 < z → count y c t z ≤ count y b t z) :
    value y b t ≤ value y c t := by
  let w (v : ι) (j : ℕ) := t^j * y v
  let s : Finset ℝ := univ.biUnion (fun v => (range (max (b v) (c v))).image (w v))
  have hs (z : ℝ) (hz : z ∈ s) : 0 < z := by
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mul_pos (pow_pos ht j) (hy v)
  obtain ⟨δ,hδ,hmesh,_⟩ := mesh s hs
  have integrate (a : ι → ℕ) (ha : ∀ v, a v ≤ max (b v) (c v)) :
      (1-t) * (∑ z ∈ s, count y a t z * δ z) = (∑ v, y v) - value y a t := by
    have hcost :
        (∑ z ∈ s, count y a t z * δ z) = ∑ v, ∑ j ∈ range (a v), w v j := by
      unfold count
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
      simp only [ite_mul, one_mul, zero_mul, w]
    rw [hcost, mul_sum]
    unfold value
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun v _ => prefix_cost t (y v) (a v))
  have h := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := s) (fun z hz => mul_le_mul_of_nonneg_right (hr z (hs z hz)) (hδ z hz)))
    (sub_nonneg.mpr ht1.le)
  rw [integrate c (fun _ => le_max_right _ _), integrate b (fun _ => le_max_left _ _)] at h
  exact (sub_le_sub_iff_left _).mp h

def mass (k : ℕ) (D : ι → ℕ) (a x : ℝ) (v : ι) : ℝ :=
  (1+x^k)^(-(D v : ℝ)/(k:ℝ)) * (1+a^k)^((D v : ℝ)/(k:ℝ))

def flow (k : ℕ) (D : ι → ℕ) (a : ℝ) (b : ι → ℕ) (x : ℝ) : ℝ :=
  value (mass k D a x) b x

theorem cont (k : ℕ) (D : ι → ℕ) (a : ℝ) (b : ι → ℕ) :
    ContinuousOn (flow k D a b) (Set.Ioi 0) := by
  unfold flow value mass
  refine continuousOn_finset_sum _ fun v _ => ?_
  have hbase : ContinuousOn (fun t : ℝ => 1 + t^k) (Set.Ioi 0) :=
    (continuous_const.add (continuous_id.pow k)).continuousOn
  refine (continuous_id.pow (b v)).continuousOn.mul
    ((hbase.rpow_const ?_).mul continuousOn_const)
  intro t ht
  exact Or.inl (ne_of_gt (add_pos zero_lt_one (pow_pos (Set.mem_Ioi.mp ht) k)))

theorem restart_deriv {k : ℕ} {a x : ℝ} (D b : ι → ℕ) (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (flow k D a b)
      ((∑ v, ((b v : ℝ) - (x^k/(1+x^k)) * (D v : ℝ)) *
        (x ^ b v * mass k D a x v)) / x) x := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  unfold flow value
  refine HasDerivAt.fun_sum (fun v _ => ?_)
  have h := (term_deriv (D v) (b v) hk hx).mul_const ((1+a^k)^((D v : ℝ)/(k:ℝ)))
  simp only [mass, div_eq_mul_inv, mul_assoc] at h ⊢
  convert h using 1
  ring

def Data (m k : ℕ) (D : ι → ℕ) (a : ℝ) (C : Finset (ι → ℕ)) : Prop :=
  ∀ x : ℝ, a < x → x < 1 → ∃ b ∈ C,
     (∀ c ∈ C, ∀ z : ℝ, 0 < z → count (mass k D a x) c x z ≤ count (mass k D a x) b x z) ∧
     RowBudget m D b (x^k) (fun v => x^b v * mass k D a x v)

theorem variable_base {k m : ℕ} {a L : ℝ} {D : ι → ℕ} {C : Finset (ι → ℕ)}
    (hk : 0 < k) (ha : 0 < a) (ha1 : a < 1) (hn : C.Nonempty)
    (low : ∀ b ∈ C, L ≤ ∑ v, a ^ b v)
    (h : Data m k D a C) :
    L ≤ ∑ v, ((1+a^k)/2)^((D v : ℝ)/(k:ℝ)) := by
  obtain ⟨b,hb⟩ := hn
  have hm (v : ι) : mass k D a a v = 1 := by
    unfold mass
    rw [neg_div, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have he : (∑ v, ((1+a^k)/2)^((D v : ℝ)/(k:ℝ))) = flow k D a b 1 := by
    unfold flow value mass
    refine sum_congr rfl ?_
    intro v _
    rw [one_pow, one_mul, one_pow, one_add_one_eq_two, neg_div, Real.rpow_neg (by norm_num),
      Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm]
  rw [he]
  refine envelope_end C (flow k D a) ha ha1 (cont k D a) ?_ ?_ b hb
  · intro c hc
    simpa only [flow, value, hm, mul_one] using low c hc
  · intro x hx
    obtain ⟨c,hc,hmax,hbudget⟩ := h x hx.1 hx.2
    have hx0 := ha.trans hx.1
    have hpos (v : ι) : 0 < mass k D a x v := by unfold mass; positivity
    have hs := rows (pow_pos hx0 k) (fun v => mul_pos (pow_pos hx0 (c v)) (hpos v)) hbudget
    exact ⟨c,hc,fun z hz => prefix_min hpos hx0 hx.2 (hmax z hz),
      _,div_nonneg hs hx0.le,restart_deriv D c hk hx0⟩

theorem ladder {k m N : ℕ} {a : ℝ} {D : ι → ℕ} {C : Finset (ι → ℕ)}
    (hk : 0 < k) (ha : 0 < a) (ha1 : a < 1) (hn : C.Nonempty)
    (order : ∀ b ∈ C, ∃ e : Fin N ≃ ι, ∀ j, b (e j) ≤ (k-1)*j.val)
    (h : Data m k D a C) :
    (∑ j : Fin N, (a^(k-1))^j.val) ≤ ∑ v, ((1+a^k)/2)^((D v : ℝ)/(k:ℝ)) := by
  refine variable_base hk ha ha1 hn ?_ h
  intro b hb
  obtain ⟨e,he⟩ := order b hb
  rw [← Equiv.sum_comp e (fun v => a ^ b v)]
  refine sum_le_sum ?_
  intro j _
  rw [← pow_mul]
  exact pow_le_pow_of_le_one ha.le ha1.le (he j)
end F6.Restart
