import Order
import Lift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/- Analytic rigidity of a finite minimum. No total-rank or block-size hypothesis. -/
noncomputable section
namespace F6.Restart
open Set Finset Filter Topology
variable {ι : Type} [Fintype ι] {D b : ι → ℕ} {a L : ℝ} {k m N : ℕ}

theorem flow_analytic (k : ℕ) (D b : ι → ℕ) (a : ℝ) :
    AnalyticOnNhd ℝ (flow k D a b) (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  unfold flow value mass
  refine Finset.analyticAt_fun_sum _ (fun v _ => ?_)
  refine (analyticAt_id.fun_pow _).mul (AnalyticAt.mul ?_ analyticAt_const)
  have ht : AnalyticAt ℝ (fun y : ℝ => 1 + y^k) x :=
    analyticAt_const.add (analyticAt_id.fun_pow k)
  have he : AnalyticAt ℝ (fun y : ℝ =>
      Real.exp (Real.log (1+y^k) * (-(D v:ℝ)/(k:ℝ)))) x :=
    ((ht.log (by positivity)).mul analyticAt_const).rexp'
  refine he.congr ?_
  filter_upwards [Ioi_mem_nhds hx0] with y hy
  exact (Real.rpow_def_of_pos (add_pos zero_lt_one (pow_pos (Set.mem_Ioi.mp hy) k)) _).symm

theorem flat_branch {β : Type} (C : Finset β) (f : β → ℝ → ℝ)
    (ha : 0 < a) (ha1 : a < 1) (han : ∀ b, AnalyticOnNhd ℝ (f b) (Set.Ioi 0))
    (he : ∀ x ∈ Set.Ioo a 1, ∃ b ∈ C, f b x = L) :
    ∃ b ∈ C, ∀ y : ℝ, 0 < y → f b y = L := by
  obtain ⟨t,ht,ht1⟩ := exists_between ha1
  have ex : ∃ b ∈ C, ∃ᶠ x in 𝓝[≠] t, f b x = L := by
    by_contra! bad
    have all : ∀ᶠ x in 𝓝[≠] t, ∀ b ∈ C, f b x ≠ L := by
      apply (eventually_all_finset C).mpr
      intro b hb
      exact Filter.not_frequently.mp (bad b hb)
    have win : ∀ᶠ x in 𝓝[≠] t, x ∈ Set.Ioo a 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ x in 𝓝 t, x ∈ Set.Ioo a 1 from Ioo_mem_nhds ht ht1)
    obtain ⟨x,hx,hn⟩ := (win.and all).exists
    obtain ⟨b,hb,heq⟩ := he x hx
    exact hn b hb heq
  obtain ⟨b,hb,hfreq⟩ := ex
  have hc : AnalyticOnNhd ℝ (fun _ : ℝ => L) (Set.Ioi 0) := fun _ _ => analyticAt_const
  have eq := (han b).eqOn_of_preconnected_of_frequently_eq hc
    isPreconnected_Ioi (Set.mem_Ioi.mpr (ha.trans ht)) hfreq
  exact ⟨b,hb,fun _ hy => eq (Set.mem_Ioi.mpr hy)⟩

theorem no_flat (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1) (hD : ∀ i, D i ≤ m)
    (j : ι) (hj : 0 < b j) (hj' : b j ≤ k-1)
    (h : ∀ y : ℝ, 0 < y → flow k D a b y = L) : False := by
  have hL : 0 ≤ L := by
    rw [← h a ha]
    unfold flow value mass
    exact sum_nonneg fun i _ => by positivity
  let x := min a (1/((m:ℝ)*L+1))
  have hx : 0 < x := by unfold x; positivity
  have hxa : x ≤ a := min_le_left _ _
  have hx1 := hxa.trans ha1.le
  have hsmall : x*((m:ℝ)*L) < 1 := by
    have hn : x ≤ 1/((m:ℝ)*L+1) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < (m:ℝ)*L+1)).mp hn
    linarith
  let w := fun i => x ^ b i * mass k D a x i
  have hw (i : ι) : 0 ≤ w i := by unfold w mass; positivity
  have hmass : 1 ≤ mass k D a x j := by
    unfold mass
    rw [neg_div,Real.rpow_neg (by positivity)]
    exact (one_le_inv_mul₀ (by positivity : 0 < (1+x^k)^((D j:ℝ)/(k:ℝ)))).mpr
      (Real.rpow_le_rpow (by positivity) (add_le_add_left (pow_le_pow_left₀ hx.le hxa k) _)
        (by positivity))
  have low : x^(k-1) ≤ ∑ i, (b i:ℝ)*w i := by
    have hbj : (1:ℝ) ≤ b j := by exact_mod_cast hj
    refine le_trans ?_ (single_le_sum (f:=fun i => (b i:ℝ)*w i)
      (fun i _ => mul_nonneg (by positivity) (hw i)) (mem_univ j))
    calc
      _ ≤ x ^ b j := pow_le_pow_of_le_one hx.le hx1 hj'
      _ ≤ w j := le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := le_mul_of_one_le_left (hw j) hbj
  have hd := restart_deriv (k:=k) (a:=a) D b (by omega) hx
  have hz := hd.unique ((hasDerivAt_const x L).congr_of_eventuallyEq
    (show flow k D a b =ᶠ[𝓝 x] (fun _ => L) by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy))
  have he : (∑ i, ((b i:ℝ) - (x^k/(1+x^k)) * (D i:ℝ)) * w i) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hx.ne'
  simp_rw [sub_mul, sum_sub_distrib] at he
  have upper : (∑ i, x^k/(1+x^k)*(D i:ℝ)*w i) ≤ x^k*(m:ℝ)*L := by
    have hsum : (∑ i, w i) = L := h x hx
    rw [← hsum, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hw i)
    exact mul_le_mul (div_le_self (by positivity) (by simp; positivity))
      (Nat.cast_le.mpr (hD i)) (by positivity) (by positivity)
  have hgt : x^k*(m:ℝ)*L < x^(k-1) := by
    calc
      _ = x^(k-1)*(x*((m:ℝ)*L)) := by
        rw [← mul_assoc (x^(k-1)), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        ring
      _ < _ := mul_lt_of_lt_one_right (by positivity) hsmall
  exact (not_lt.mpr (low.trans ((sub_eq_zero.mp he).le.trans upper))) hgt

/-- Complete strictness after the local scan and rank conditions.
The common rank and collision-class pattern are unnecessary at this stage. -/
theorem strict_ladder {C : Finset (ι → ℕ)}
    (hk : 2 ≤ k) (hN : 2 ≤ N) (ha : 0 < a) (ha1 : a < 1)
    (hn : C.Nonempty) (hD : ∀ i, D i ≤ m)
    (order : ∀ b ∈ C, ∃ e : Fin N ≃ ι, ∀ j, b (e j) ≤ (k-1)*j.val)
    (h : Data m k D a C) :
    (∑ j : Fin N, (a^(k-1))^j.val) < ∑ v, ((1+a^k)/2)^((D v : ℝ)/(k:ℝ)) := by
  let L := ∑ j : Fin N, (a^(k-1))^j.val
  let f := flow k D a
  have at_a (b : ι → ℕ) : f b a = ∑ i, a^b i := by
    have hm (v : ι) : mass k D a a v = 1 := by
      unfold mass
      rw [neg_div, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    simp only [f, flow, value, hm, mul_one]
  have low (b) (hb : b ∈ C) : L ≤ f b a := by
    obtain ⟨e,he⟩ := order b hb
    rw [at_a, ← Equiv.sum_comp e (fun v => a ^ b v)]
    apply sum_le_sum
    intro j _
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le ha1.le (he j)
  have select (x : ℝ) (hx : x ∈ Set.Ioo a 1) :
      ∃ b ∈ C, (∀ c ∈ C, f b x ≤ f c x) ∧ ∃ r, 0 ≤ r ∧ HasDerivAt (f b) r x := by
    obtain ⟨c,hc,hmax,hbudget⟩ := h x hx.1 hx.2
    have hx0 := ha.trans hx.1
    have hpos (v : ι) : 0 < mass k D a x v := by unfold mass; positivity
    have hs := rows (pow_pos hx0 k) (fun v => mul_pos (pow_pos hx0 (c v)) (hpos v)) hbudget
    exact ⟨c,hc,fun z hz => prefix_min hpos hx0 hx.2 (hmax z hz),
      _,div_nonneg hs hx0.le,restart_deriv D c (by omega) hx0⟩
  by_contra! hbad
  obtain ⟨i,hi⟩ := hn
  have he : f i 1 ≤ L := by
    refine le_trans (le_of_eq ?_) hbad
    unfold f flow value mass
    refine sum_congr rfl ?_
    intro v _
    rw [one_pow, one_mul, one_pow, one_add_one_eq_two, neg_div, Real.rpow_neg (by norm_num),
      Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm, div_eq_mul_inv]
  have eq (x : ℝ) (hx : x ∈ Set.Ioo a 1) : ∃ b ∈ C, f b x = L := by
    obtain ⟨b,hb,hmin,_⟩ := select x hx
    have lo := envelope_bound C f ha hx.1.le hx.2.le (cont k D a) low
      (fun y hy => select y ⟨hy.1,hy.2.trans_lt hx.2⟩) b hb
    have up := envelope_end C f (ha.trans hx.1) hx.2 (cont k D a) hmin
      (fun y hy => select y ⟨hx.1.trans hy.1,hy.2⟩) i hi
    exact ⟨b,hb,le_antisymm (up.trans he) lo⟩
  obtain ⟨b,hb,hflat⟩ := flat_branch C f ha ha1 (fun c => flow_analytic k D c a) eq
  obtain ⟨e,he'⟩ := order b hb
  let j : Fin N := ⟨1,by omega⟩
  have hj : b (e j) ≤ k-1 := by simpa [j] using he' j
  have hp : 0 < b (e j) := by
    by_contra! hz
    have hz' : b (e j) = 0 := Nat.eq_zero_of_le_zero hz
    have gt : L < f b a := by
      rw [at_a, ← Equiv.sum_comp e (fun v => a ^ b v)]
      refine sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩
      · intro l _
        rw [← pow_mul]
        exact pow_le_pow_of_le_one ha.le ha1.le (he' l)
      · rw [hz',pow_zero,show j.val = 1 from rfl,pow_one]
        exact pow_lt_one₀ ha.le ha1 (by omega)
    exact gt.ne (hflat a ha).symm
  exact no_flat hk ha ha1 hD (e j) hp hj hflat

end F6.Restart
