import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow

namespace F6
open Set Filter Topology
/-- Only one minimizing branch at each point needs a nonnegative slope. -/
theorem envelope_bound {β : Type} (C : Finset β) (f : β → ℝ → ℝ)
    {a y L : ℝ} (ha : 0 < a) (hay : a ≤ y) (hy : y ≤ 1)
    (hc : ∀ b, ContinuousOn (f b) (Ioi 0))
    (low : ∀ b ∈ C, L ≤ f b a)
    (select : ∀ x ∈ Ioc a y, ∃ b ∈ C, (∀ c ∈ C, f b x ≤ f c x) ∧
        ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (f b) r x) :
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
  obtain ⟨b,hb,hm,r,hr,hd⟩ := select (q j) ⟨hleft, (hq j).2⟩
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

/-- A finite lower bound extends to the common right endpoint.
No sign condition on a particular tied basis at the endpoint is needed. -/
theorem envelope_end {β : Type} (C : Finset β) (f : β → ℝ → ℝ)
    {a L : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hc : ∀ b, ContinuousOn (f b) (Ioi 0))
    (low : ∀ b ∈ C, L ≤ f b a)
    (select : ∀ x ∈ Ioo a 1, ∃ b ∈ C, (∀ c ∈ C, f b x ≤ f c x) ∧
        ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (f b) r x) :
    ∀ b ∈ C, L ≤ f b 1 := by
  intro b hb
  have hcon : ContinuousAt (f b) 1 := (hc b).continuousAt (Ioi_mem_nhds zero_lt_one)
  apply ge_of_tendsto (hcon.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
  filter_upwards [Ioo_mem_nhdsLT ha1] with y hy
  exact envelope_bound C f ha hy.1.le hy.2.le hc low
    (fun x hx => select x ⟨hx.1, hx.2.trans_lt hy.2⟩) b hb

end F6
