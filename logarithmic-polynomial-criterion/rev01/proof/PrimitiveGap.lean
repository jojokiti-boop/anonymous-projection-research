import Window
namespace F6
open Set Filter Topology
/-- Only one minimizing branch at each point needs a nonnegative slope. -/
theorem envelope_closed {β : Type} (C : Finset β) (f : β → ℝ → ℝ)
    {a y L : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hy : y ≤ 1)
    (hc : ∀ b, ContinuousOn (f b) (Ici 0))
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
    exact ((hc j).mono (fun x hx => ha.trans hx.1)).add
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
    linarith [low j hj, mul_nonneg he.le ha]
  obtain ⟨b,hb,hm,halt⟩ := select (q j) ⟨hleft, (hq j).2⟩
  rcases halt with hstop | ⟨r,hr,hd⟩
  · have hlt := (least i hi y ⟨hay,le_rfl⟩).trans_lt hsmall
    have hu := hm j hj
    have hp := mul_pos he (ha.trans_lt hleft)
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



noncomputable section
open Finset
set_option maxHeartbeats 950000
variable {ι : Type} [Fintype ι] {k m : ℕ} {D b : ι → ℕ} {T x : ℝ}

def gainP (m k : ℕ) (t : ℝ) : ℝ :=
  let d := k-1
  t^d - (d:ℝ)/k*t^k - ((d:ℝ)*((m:ℝ)/k+1))/((d+k:ℕ):ℝ)*t^(d+k)

theorem gainP_deriv (m : ℕ) (hk : 2 ≤ k) (hx : 0 < x) :
    HasDerivAt (gainP m k)
      ((((k-1:ℕ):ℝ)*x^(k-1)*(1-x-((m:ℝ)/k+1)*x^k))/x) x := by
  have der (n : ℕ) : HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*(x^n/x)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (n:ℝ)) (Or.inl hx.ne')
    simpa only [Real.rpow_sub_one hx.ne', Real.rpow_natCast] using h
  let d := k-1
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdp : 0 < ((d+k:ℕ):ℝ) := by exact_mod_cast (show 0 < d+k by omega)
  have hh := ((der d).sub ((der k).const_mul ((d:ℝ)/k))).sub
    ((der (d+k)).const_mul ((d:ℝ)*((m:ℝ)/k+1)/((d+k:ℕ):ℝ)))
  convert hh using 1
  change (d:ℝ)*x^d*(1-x-((m:ℝ)/k+1)*x^k)/x = _
  rw [pow_add]
  have e : x^k = x^d*x := by rw [← pow_succ,show d+1=k by omega]
  rw [e]
  field_simp

theorem gainP_bound (m : ℕ) (_hk : 2 ≤ k) (hx : 0 ≤ x) : gainP m k x ≤ x^(k-1) := by
  unfold gainP
  dsimp
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem branch_zero (m : ℕ) (hk : 2 ≤ k) (D : ι → ℕ) (hb : Seeds k b) :
    1 ≤ branch k D b 0 - gainP m k 0 := by
  obtain ⟨i,j,_,hi,_⟩ := hb
  have h1 : 1 ≤ branch k D b 0 := by
    unfold branch
    refine le_trans ?_ (single_le_sum (f:=fun v => (0:ℝ)^b v * (1+0^k)^(-(D v:ℝ)/(k:ℝ)))
      (fun v _ => by positivity) (mem_univ i))
    simp [hi,zero_pow (show k ≠ 0 by omega)]
  have h2 := gainP_bound m hk (le_refl (0:ℝ))
  rw [zero_pow (show k-1 ≠ 0 by omega)] at h2
  linarith

def ShortSlope (m k : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1/2 → ∀ D j : ℕ, D ≤ m → 0 < j → j ≤ k-1 →
    ((k-1:ℕ):ℝ)*x^(k-1)*(1-x-((m:ℝ)/k+1)*x^k) ≤
      ((j:ℝ)*(x^j*(1+x^k)^(-(D:ℝ)/(k:ℝ))-x^k))/(1+x^k)

theorem primitive_slope (hk : 2 ≤ k) (hx : 0 < x) (hxT : x ≤ T) (hT2 : T ≤ 1/2)
    (hsh : ShortSlope m k) (hz : 1+T^(k-1) ≤ 2*(1+T^k)^(-(m:ℝ)/(k:ℝ)))
    (hD : ∀ v, D v ≤ m) (hb : Seeds k b)
    (hu : RowBudget m D b (x^k) (score k D b x)) :
    1 ≤ branch k D b x - gainP m k x ∨
    ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (fun t => branch k D b t - gainP m k t) r x := by
  classical
  have hT : T < 1 := by linarith
  have hx1 := hxT.trans_lt hT
  have hT0 := hx.trans_le hxT
  let Y := (1+T^k)^(-(m:ℝ)/(k:ℝ))
  let y (v : ι) := (1+x^k)^(-(D v:ℝ)/(k:ℝ))
  have ly (v : ι) : Y ≤ y v := by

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
    have hz' : 1+gainP m k x ≤ 2*Y := by
      exact (add_le_add le_rfl ((gainP_bound m hk hx.le).trans (pow_le_pow_left₀ hx.le hxT _))).trans hz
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
  have pos : 0 < 1+x^k := by positivity
  rw [mul_comm (1+x^k)] at clip
  have hsl := (hsh x hx (hxT.trans hT2) (D j) (b j) (hD j) (by omega) hj).trans
    ((div_le_iff₀ pos).mpr clip)
  refine ⟨_,?_,(branch_deriv (D:=D) (b:=b) hk' hx).sub (gainP_deriv m hk hx)⟩
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right hsl hx.le)

theorem primitive_bound (hk : 2 ≤ k) (h : Profile m k D) (ht : 0 < T) (hT2 : T ≤ 1/2)
    (hsh : ShortSlope m k) (hz : 1+T^(k-1) ≤ 2*(1+T^k)^(-(m:ℝ)/(k:ℝ))) :
    1+gainP m k T ≤ ∑ v, (2:ℝ)^(-(D v:ℝ)/(k:ℝ)) := by
  have hT : T < 1 := by linarith
  obtain ⟨hD,L,⟨i,hi⟩,seed,hL⟩ := h
  let f := fun b : ι → ℕ => fun t : ℝ => branch k D b t - gainP m k t
  have hc (b) : ContinuousOn (f b) (Ici 0) := by
    have c : ContinuousOn (branch k D b) (Ici 0) := by
      unfold branch
      refine continuousOn_finset_sum _ fun v _ => ?_
      have hbase : ContinuousOn (fun t : ℝ => 1 + t^k) (Ici 0) :=
        (continuous_const.add (continuous_id.pow k)).continuousOn
      refine (continuous_id.pow _).continuousOn.mul (hbase.rpow_const ?_)
      intro t ht
      have : 0 ≤ t := ht
      exact Or.inl (by positivity)
    apply c.sub
    unfold gainP
    exact ((continuous_id.pow _).sub (continuous_const.mul (continuous_id.pow _)) |>.sub
      (continuous_const.mul (continuous_id.pow _))).continuousOn
  have hlow (j) (hj : j ∈ L) : 1+gainP m k T ≤ branch k D j T := by
    apply le_sub_iff_add_le.mp
    refine envelope_closed L f (le_refl 0) ht.le hT.le hc
      (fun b hb => branch_zero m hk D (seed b hb)) ?_ j hj
    intro t hh
    have ht0 := hh.1
    have ht1 := hh.2.trans_lt hT
    obtain ⟨b,hb,hr,hu⟩ := hL t ht0 ht1
    exact ⟨b,hb,fun c h => sub_le_sub_right (greedy ht0 ht1 (hr c h)) _,
      primitive_slope hk ht0 hh.2 hT2 hsh hz hD (seed b hb) hu⟩
  rw [← branch_one k D i]
  refine envelope_end L (branch k D) ht hT (branch_continuous k D) hlow ?_ i hi
  intro t hh
  have ht0 := ht.trans hh.1
  obtain ⟨b,hb,hr,hu⟩ := hL t ht0 hh.2
  refine ⟨b,hb,fun c h => greedy ht0 hh.2 (hr c h),slope (by omega) ht0 ?_⟩
  exact rows (pow_pos ht0 k) (fun v => by positivity) hu


end
end F6
