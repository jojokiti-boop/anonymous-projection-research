import PrimitiveGap
import PolySlope

/-!
The polynomial lower bound for every parameter in the open unit interval.
Ordering the constants first at positive primitive slope is forced by the
scores. A threshold count detects the number of zero exponents directly,
so the proof applies to the abstract Profile without a connectivity premise.
-/
noncomputable section
namespace F6
open Finset Set
variable {k m d j : ℕ} {x T : ℝ}

/-- The telescoping argument compares the entire clipped contributions,
including the subtracted power. It works on the full unit interval. -/
theorem clipped_power (hx : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hj : 1 ≤ j) (hjd : j ≤ d) :
    (d:ℝ)*x^d*(y-x) ≤ (j:ℝ)*(x^j*y-x^(d+1)) := by
  have tel (n : ℕ) :
      (∑ i ∈ range n, x^(j+i)*y*(1-x)) = y*(x^j-x^(j+n)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,← Nat.add_assoc,pow_succ]; ring
  have hle : ∑ _i ∈ range (d-j), x^d*(y-x) ≤
      ∑ i ∈ range (d-j), x^(j+i)*y*(1-x) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx.le hx1.le (by omega : j+i ≤ d))
      (mul_nonneg hy (sub_nonneg.mpr hx1.le)))
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.le _)
    linarith only [mul_le_mul_of_nonneg_right hy1 hx.le]
  rw [tel,Nat.add_sub_of_le hjd,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hjd] at hle
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp := mul_nonneg hy (sub_nonneg.mpr (pow_le_pow_of_le_one hx.le hx1.le hjd))
  have hmul := hle.trans (le_mul_of_one_le_left hp hj')
  rw [pow_succ]
  linarith only [hmul]

theorem full_poly_slope {D : ℕ} (hk : 2 ≤ k) (hx : 0 < x) (hx1 : x < 1)
    (hj : 1 ≤ j) (hjk : j ≤ k-1) (hD : D ≤ m) :
    ((k-1:ℕ):ℝ)*x^(k-1)*(1-x-((m:ℝ)/k+1)*x^k) ≤
      (j:ℝ)*(x^j*(1+x^k)^(-(D:ℝ)/(k:ℝ)) - x^k)/(1+x^k) := by
  let y := (1+x^k)^(-(D:ℝ)/(k:ℝ))
  have hy : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp [pow_nonneg hx.le])
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  have hp := clipped_power hx hx1 hy hy1 hj hjk
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
  have ht := clear_positive_denominator hx (pow_nonneg hx.le k)
    (by positivity : 0 ≤ (m:ℝ)/k) (attenuation_lower hx hD)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+x^k)).mpr
  rw [mul_assoc _ (1-x-((m:ℝ)/k+1)*x^k)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((k-1:ℕ):ℝ)*x^(k-1))).trans hp

variable {ι : Type} [Fintype ι] {D b : ι → ℕ}

/-- A branch value at zero plus all its accepted constants counts the labels. -/
theorem constants_hit (hk : 2 ≤ k) (hx : 0 < x) (hx1 : x < 1)
    {z : ℝ} (hz : x < z)
    (hy : ∀ v, z ≤ (1+x^k)^(-(D v:ℝ)/(k:ℝ))) (b : ι → ℕ) :
    branch k D b 0 + hits k D b x z = Fintype.card ι := by
  unfold branch hits
  rw [← sum_add_distrib]
  have ht (v : ι) (j : ℕ) :
      x^(j+1)*(1+x^k)^(-(D v:ℝ)/(k:ℝ)) < z := by
    have h1 : (1+x^k)^(-(D v:ℝ)/(k:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by simp [pow_nonneg hx.le])
        (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    refine (mul_le_of_le_one_right (by positivity) h1).trans_lt ?_
    have hh := pow_le_pow_of_le_one hx.le hx1.le (show 1 ≤ j+1 by omega)
    exact (hh.trans_eq (pow_one x)).trans_lt hz
  rw [← show (∑ _ : ι, (1:ℝ)) = Fintype.card ι by simp]
  refine sum_congr rfl ?_
  intro v _
  cases b v with
  | zero => simp [zero_pow (show k ≠ 0 by omega)]
  | succ n =>
    rw [sum_range_succ']
    simp [zero_pow (show k ≠ 0 by omega),hy v,fun j => not_le.mpr (ht v j)]

theorem two_zeros (hk : 2 ≤ k) (D : ι → ℕ) {i j : ι} (hij : i ≠ j)
    (hi : b i = 0) (hj : b j = 0) : 2 ≤ branch k D b 0 := by
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ)
    (f:=fun v => (0:ℝ)^b v * (1+0^k)^(-(D v:ℝ)/(k:ℝ))) (subset_univ _) (by
       intro v _ _
       rw [zero_pow (show k ≠ 0 by omega)]
       positivity))
  norm_num [hij,hi,hj,zero_pow (show k ≠ 0 by omega)]

theorem branch_closed (k : ℕ) (D b : ι → ℕ) : ContinuousOn (branch k D b) (Ici 0) := by
  unfold branch
  refine continuousOn_finset_sum _ fun v _ => ?_
  have hbase : ContinuousOn (fun t : ℝ => 1 + t^k) (Ici 0) :=
    (continuous_const.add (continuous_id.pow k)).continuousOn
  refine (continuous_id.pow _).continuousOn.mul (hbase.rpow_const ?_)
  intro t ht
  have : 0 ≤ t := ht
  exact Or.inl (by positivity)

/-- The clipping argument needs a second exponent of positive degree
only at points where the primitive is growing. At those points the
threshold for the constants detects the minimal initial value. -/
theorem uncapped_slope {c : ι → ℕ} (hk : 2 ≤ k) (hx : 0 < x) (hx1 : x < 1)
    (hD : ∀ v, D v ≤ m) (hb : Seeds k b) (hc : branch k D c 0 < 2)
    (hdom : ∀ z : ℝ, 0 < z → hits k D c x z ≤ hits k D b x z)
    (hu : RowBudget m D b (x^k) (score k D b x)) :
    ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (fun t => branch k D b t - gainP m k t) r x := by
  have hw (v : ι) : 0 < score k D b x v := by unfold score; positivity
  have hk' : 0 < k := by omega
  by_cases hq : 0 < 1-x-((m:ℝ)/k+1)*x^k
  · let z := 1-((m:ℝ)/k)*x^k
    have hz : x < z := by unfold z; linarith only [hq,pow_pos hx k]
    have hy (v : ι) : z ≤ (1+x^k)^(-(D v:ℝ)/(k:ℝ)) := attenuation_lower hx (hD v)
    have hf : branch k D b 0 < 2 := by
      have hb0 := constants_hit hk hx hx1 hz hy b
      have hc0 := constants_hit hk hx hx1 hz hy c
      linarith only [hb0,hc0,hc,hdom z (hx.trans hz)]
    obtain ⟨i,j,hij,hi,hj⟩ := hb
    have hj1 : 1 ≤ b j := by
      by_contra! hn
      exact (not_lt.mpr (two_zeros hk D hij hi (by omega))) hf
    have hw1 (v : ι) : score k D b x v ≤ 1 := by
      apply mul_le_one₀ (pow_le_one₀ hx.le hx1.le) (by positivity)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simp [pow_nonneg hx.le])
        (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    have clip := clipped j (pow_pos hx k) hw hw1 (threshold_of_nullities hu)
    have pos : 0 < 1+x^k := by positivity
    rw [mul_comm (1+x^k)] at clip
    have hsl := (full_poly_slope hk hx hx1 hj1 hj (hD j)).trans ((div_le_iff₀ pos).mpr clip)
    refine ⟨_,?_,(branch_deriv (D:=D) (b:=b) hk' hx).sub (gainP_deriv m hk hx)⟩
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hsl hx.le)
  · obtain ⟨s,hs,hder⟩ := slope hk' hx (D:=D) (b:=b) (rows (pow_pos hx k) hw hu)
    refine ⟨_,?_,hder.sub (gainP_deriv m hk hx)⟩
    exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hq)) hx.le).trans hs)

set_option maxHeartbeats 900000

theorem uncapped (hk : 2 ≤ k) (h : Profile m k D) (ht : 0 < T) (hT : T < 1) :
    1 + gainP m k T ≤ ∑ v, (2:ℝ)^(-(D v:ℝ)/(k:ℝ)) := by
  obtain ⟨hD,L,⟨i,hi⟩,seed,hL⟩ := h
  rw [← branch_one k D i]
  refine envelope_end L (branch k D) ht hT (branch_continuous k D) ?_ ?_ i hi
  · intro j hj
    by_cases high : ∀ c ∈ L, 2 ≤ branch k D c 0
    · have htwo : 1 + gainP m k T ≤ 2 := by
        linarith only [gainP_bound m hk ht.le,pow_le_one₀ ht.le hT.le (n:=k-1)]
      apply le_trans htwo
      refine envelope_closed L (branch k D) (le_refl 0) ht.le hT.le
        (branch_closed k D) high ?_ j hj
      intro t hh
      have ht1 := hh.2.trans_lt hT
      obtain ⟨b,hb,hr,hu⟩ := hL t hh.1 ht1
      refine ⟨b,hb,fun c h => greedy hh.1 ht1 (hr c h),Or.inr (slope (by omega) hh.1 ?_)⟩
      have ht0 : 0 < t := hh.1
      exact rows (pow_pos hh.1 k) (fun v => by positivity) hu
    push_neg at high
    obtain ⟨c,hc,hc0⟩ := high
    let f := fun b : ι → ℕ => fun t : ℝ => branch k D b t - gainP m k t
    have cont (b) : ContinuousOn (f b) (Ici 0) := by
      apply (branch_closed k D b).sub
      unfold gainP
      exact ((continuous_id.pow _).sub (continuous_const.mul (continuous_id.pow _)) |>.sub
        (continuous_const.mul (continuous_id.pow _))).continuousOn
    apply le_sub_iff_add_le.mp
    refine envelope_closed L f (le_refl 0) ht.le hT.le cont
      (fun b hb => branch_zero m hk D (seed b hb)) ?_ j hj
    intro t hh
    have ht1 := hh.2.trans_lt hT
    obtain ⟨b,hb,hr,hu⟩ := hL t hh.1 ht1
    exact ⟨b,hb,fun a ha => sub_le_sub_right (greedy hh.1 ht1 (hr a ha)) _,
      Or.inr (uncapped_slope hk hh.1 ht1 hD (seed b hb) hc0 (hr c hc) hu)⟩
  intro t hh
  have ht0 := ht.trans hh.1
  obtain ⟨b,hb,hr,hu⟩ := hL t ht0 hh.2
  refine ⟨b,hb,fun c h => greedy ht0 hh.2 (hr c h),slope (by omega) ht0 ?_⟩
  exact rows (pow_pos ht0 k) (fun v => by positivity) hu
end F6
