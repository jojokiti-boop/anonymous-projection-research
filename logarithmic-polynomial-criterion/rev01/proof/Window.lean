import Clip
namespace F6
open Set Filter Topology
/-- Only one minimizing branch at each point needs a nonnegative slope. -/
theorem envelope_barrier {β : Type} (C : Finset β) (f : β → ℝ → ℝ)
    {a y L : ℝ} (ha : 0 < a) (hay : a ≤ y) (hy : y ≤ 1)
    (hc : ∀ b, ContinuousOn (f b) (Ioi 0))
    (low : ∀ b ∈ C, L ≤ f b a)
    (select : ∀ x ∈ Ioc a y, ∃ b ∈ C, (∀ c ∈ C, f b x ≤ f c x) ∧
        (L ≤ f b x ∨ ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (f b) r x)) :
    ∀ b ∈ C, L ≤ f b y := by
  classical
  intro i hi
  by_contra! h
  let e := (L - f i y)/2
  have he : 0 < e := by unfold e; linarith
  let g (j : β) (x : ℝ) := f j x + e*x
  have hsmall : g i y < L := by
    have h1 := mul_le_mul_of_nonneg_left hy he.le
    unfold g
    unfold e at *
    linarith
  have ex (j : β) : ∃ x ∈ Icc a y, IsMinOn (g j) (Icc a y) x := by
    apply isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hay)
    exact ((hc j).mono (fun x hx => ha.trans_le hx.1)).add
      (continuous_const.mul continuous_id).continuousOn
  choose q hq hqmin using ex
  obtain ⟨j, hj, hjmin⟩ := C.exists_min_image (fun b => g b (q b)) ⟨i, hi⟩
  have least (b : β) (hb : b ∈ C) (x : ℝ) (hx : x ∈ Icc a y) :
      g j (q j) ≤ g b x := (hjmin b hb).trans (hqmin b hx)
  have hleft : a < q j := by
    refine (hq j).1.lt_of_ne ?_
    intro hx
    have hle := (least i hi y ⟨hay, le_rfl⟩).trans_lt hsmall
    rw [← hx] at hle
    change f j a + e*a < L at hle
    linarith [low j hj, mul_pos he ha]
  obtain ⟨b,hb,hm,halt⟩ := select (q j) ⟨hleft, (hq j).2⟩
  rcases halt with hstop | ⟨r,hr,hd⟩
  · have hlt := (least i hi y ⟨hay,le_rfl⟩).trans_lt hsmall
    have hu := hm j hj
    have hp := mul_pos he (ha.trans hleft)
    unfold g at hlt
    linarith
  have hg : HasDerivAt (g b) (r + e) (q j) := by
    simpa [g] using hd.add ((hasDerivAt_id' (q j)).const_mul e)
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).1
  obtain ⟨z,hz,hpos⟩ := ((show ∀ᶠ z in 𝓝[<] q j, z ∈ Ioo a (q j) from
    Ioo_mem_nhdsLT hleft).and (hs.eventually (lt_mem_nhds (show 0 < r + e by linarith)))).exists
  have ge : g b (q j) ≤ g b z :=
    (add_le_add_right (hm j hj) (e*q j)).trans
       (least b hb z ⟨hz.1.le, hz.2.le.trans (hq j).2⟩)
  rw [slope_def_field] at hpos
  exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ge)
    (sub_nonpos.mpr hz.2.le))) hpos


open Finset
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] {k m : ℕ} {D b : ι → ℕ} {T x C Y a : ℝ}

theorem window_slope (hk : 2 ≤ k) (hx : 0 < x) (hxT : x ≤ T) (hT : T < 1)
    (hC : 0 ≤ C) (hy : Y ≤ (1+T^k)^(-(m:ℝ)/(k:ℝ)))
    (hc : C*((k-1:ℕ):ℝ)*(1+T^k) ≤ Y-T) (hz : 1+C*T^(k-1) ≤ 2*Y)
    (hD : ∀ v, D v ≤ m) (hb : Seeds k b)
    (hu : RowBudget m D b (x^k) (score k D b x)) :
    1 ≤ branch k D b x - C*x^(k-1) ∨
    ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (fun t => branch k D b t - C*t^(k-1)) r x := by
  classical
  have hx1 := hxT.trans_lt hT
  have hT0 := hx.trans_le hxT
  have hyT : T ≤ Y := sub_nonneg.mp (le_trans (by positivity) hc)
  have hy0 := hT0.trans_le hyT
  let y (v : ι) := (1+x^k)^(-(D v:ℝ)/(k:ℝ))
  have ly (v : ι) : Y ≤ y v := by
    refine hy.trans ?_
    have h₁ : (1+T^k)^(-(m:ℝ)/(k:ℝ)) ≤ (1+x^k)^(-(m:ℝ)/(k:ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ hx.le hxT _))
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    exact h₁.trans (Real.rpow_le_rpow_of_exponent_le (by simp [pow_nonneg hx.le])
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (hD v))) (by positivity)))
  have hw (v : ι) : 0 < score k D b x v := by unfold score; positivity
  have hw1 (v : ι) : score k D b x v ≤ 1 := by
    apply mul_le_one₀ (pow_le_one₀ hx.le hx1.le) (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp [pow_nonneg hx.le])
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  obtain ⟨i,j,hij,hi,hj⟩ := hb
  by_cases hj0 : b j = 0
  · left
    have hz' : 1+C*x^(k-1) ≤ 2*Y :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxT _) hC)) hz
    have hh : 2*Y ≤ branch k D b x := by
      rw [two_mul]
      refine (add_le_add (ly i) (ly j)).trans ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ)
        (f:=score k D b x) (subset_univ _) (fun v _ _ => (hw v).le))
      simp [score,hij,hi,hj0,y]
    linarith
  right

  have clip := clipped j (pow_pos hx k) hw hw1 (threshold_of_nullities hu)
  have hk' : 0 < k := by omega
  have hxk : x^k = x^(k-1)*x := by rw [← pow_succ,Nat.sub_add_cancel hk']
  have hdiff : x^(k-1)*(Y-T) ≤ score k D b x j - x^k := by

    rw [hxk, mul_sub]
    unfold score
    exact sub_le_sub (mul_le_mul (pow_le_pow_of_le_one hx.le hx1.le hj)
      (ly j) hy0.le (by positivity)) (mul_le_mul_of_nonneg_left hxT (by positivity))
  have hbx : (1:ℝ) ≤ b j := by exact_mod_cast (show 1 ≤ b j by omega)
  have ht : C*((k-1:ℕ):ℝ)*(1+x^k) ≤ Y-T :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hx.le hxT _))
      (by positivity)) hc
  have hbnd := (mul_le_mul_of_nonneg_left ht (show 0 ≤ x^(k-1) by positivity)).trans hdiff
  have hsl := (le_trans hbnd (le_mul_of_one_le_left
    (le_trans (by positivity) hbnd) hbx)).trans clip
  have hd := (branch_deriv (D:=D) (b:=b) hk' hx).sub
    ((hasDerivAt_pow (k-1) x).const_mul C)
  refine ⟨_,?_,hd⟩
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hx).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 1+x^k by positivity)
  have hh : x^(k-1) = x^(k-1-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hh] at hsl
  unfold score at hsl
  convert hsl using 1; ring

theorem window_bound (hk : 2 ≤ k) (h : Profile m k D)
    (ha : 0 < a) (hat : a ≤ T) (hT : T < 1)
    (hC : 0 ≤ C) (hy : Y ≤ (1+T^k)^(-(m:ℝ)/(k:ℝ)))
    (hc : C*((k-1:ℕ):ℝ)*(1+T^k) ≤ Y-T) (hz : 1+C*T^(k-1) ≤ 2*Y)
    (start : 1+C*a^(k-1) ≤ (1+a^(k-1))*(1+a^k)^(-(m:ℝ)/(k:ℝ))) :
    1+C*T^(k-1) ≤ ∑ v, (2:ℝ)^(-(D v:ℝ)/(k:ℝ)) := by
  obtain ⟨hD,L,⟨i,hi⟩,seed,hL⟩ := h
  have hT0 := ha.trans_le hat
  let f := fun b : ι → ℕ => fun t : ℝ => branch k D b t - C*t^(k-1)
  have low (b) (hb : b ∈ L) : 1 ≤ f b a := by
    exact le_sub_iff_add_le.mpr (start.trans (initial hD (seed b hb) ha (hat.trans_lt hT)))
  have ht (j) (hj : j ∈ L) : 1+C*T^(k-1) ≤ branch k D j T := by
    apply le_sub_iff_add_le.mp
    refine envelope_barrier L f ha hat hT.le (fun b =>
      (branch_continuous k D b).sub (continuous_const.mul (continuous_id.pow _)).continuousOn)
      low ?_ j hj
    intro t ht
    have ht0 := ha.trans ht.1
    have ht1 := ht.2.trans_lt hT
    obtain ⟨b,hb,hr,hu⟩ := hL t ht0 ht1
    exact ⟨b,hb,fun c h => sub_le_sub_right (greedy ht0 ht1 (hr c h)) _,
      window_slope hk ht0 ht.2 hT hC hy hc hz hD (seed b hb) hu⟩
  rw [← branch_one k D i]
  refine envelope_end L (branch k D) hT0 hT (branch_continuous k D) ht ?_ i hi
  intro t hh
  have ht0 := hT0.trans hh.1
  obtain ⟨b,hb,hr,hu⟩ := hL t ht0 hh.2
  refine ⟨b,hb,fun c h => greedy ht0 hh.2 (hr c h),slope (by omega) ht0 ?_⟩
  exact rows (pow_pos ht0 k) (fun v => by positivity) hu

namespace Geo
open Lift
theorem separate_window {n : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (ha : 0 < a) (hat : a ≤ T) (hT : T < 1)
    (hC : 0 ≤ C) (hy : Y ≤ (1+T^k)^(-(m:ℝ)/(k:ℝ)))
    (hc : C*((k-1:ℕ):ℝ)*(1+T^k) ≤ Y-T) (hz : 1+C*T^(k-1) ≤ 2*Y)
    (start : 1+C*a^(k-1) ≤ (1+a^(k-1))*(1+a^k)^(-(m:ℝ)/(k:ℝ)))
    (test : ((2*n:ℕ):ℝ)*(base k)^m < 1+C*T^(k-1)) : Separates m k n := by
  have ht := ha.trans_le hat
  refine use_gain hk (q:=base k) (w:=0) (E:=C*T^(k-1))
    ⟨(base_pos k).le,base_le k,le_rfl,pow_nonneg (base_pos k).le _,by positivity,?_⟩ ?_
  · intro s hs U hu _ hd
    rw [zero_sum hu, mass, ← sum_coe_sort]
    simp_rw [base_pow]
    exact window_bound hk (moment hs hk U hu hd).1 ha hat hT hC hy hc hz start
  · rwa [zero_sum (by omega)]
end Geo
end F6
