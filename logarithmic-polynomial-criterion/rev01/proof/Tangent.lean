import Uncapped
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Global tangent certificate for the primitive in the coordinate t^(k-1).
The Cauchy mean value theorem avoids inverting that coordinate at zero.
-/
noncomputable section
namespace F6
open Set
variable {k : ℕ}

theorem secant_P (m : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, gainP m k b - gainP m k a =
      (1-c-((m:ℝ)/k+1)*c^k)*(b^(k-1)-a^(k-1)) := by
  let d := k-1
  let q := fun c : ℝ => 1-c-((m:ℝ)/k+1)*c^k
  let r := fun c : ℝ => (d:ℝ)*(c^d/c)
  have fp (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt (gainP m k) (q u*r u) u := by
    have hl := ha.trans_lt hu.1
    convert gainP_deriv m hk hl using 1
    unfold q r d
    ring
  have gp (u : ℝ) (hu : u ∈ Ioo a b) :
      HasDerivAt (fun t : ℝ => t^d) (r u) u := by
    have hl := ha.trans_lt hu.1
    have h := Real.hasDerivAt_rpow_const (x:=u) (p:=(d:ℝ)) (Or.inl hl.ne')
    simpa only [Real.rpow_sub_one hl.ne',Real.rpow_natCast,r] using h
  have fc : ContinuousOn (gainP m k) (Icc a b) := by
    unfold gainP
    exact ((continuous_id.pow _).sub (continuous_const.mul (continuous_id.pow _)) |>.sub
      (continuous_const.mul (continuous_id.pow _))).continuousOn
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (gainP m k) (fun u => q u*r u) hab fc fp (fun u => u^d) r
    (continuous_id.pow d).continuousOn gp
  have hd : 0 < d := by unfold d; omega
  have hr : 0 < r c := by have := ha.trans_lt hc.1; unfold r; positivity
  refine ⟨c,hc,?_⟩
  rw [← mul_assoc,mul_comm (b^d-a^d)] at he
  exact mul_right_cancel₀ hr.ne' he.symm

theorem tangent_P_nonneg (m : ℕ) (hk : 2 ≤ k) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    gainP m k t ≤ gainP m k x + (1-x-((m:ℝ)/k+1)*x^k)*(t^(k-1)-x^(k-1)) := by
  let q := fun c : ℝ => 1-c-((m:ℝ)/k+1)*c^k
  have anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : q b ≤ q a :=
    sub_le_sub (sub_le_sub_left hab 1) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha hab k) (by positivity))
  rcases lt_trichotomy x t with h|h|h
  · obtain ⟨c,hc,he⟩ := secant_P m hk hx h
    have hs := mul_le_mul_of_nonneg_right (anti hx hc.1.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx h.le (k-1)))
    unfold q at hs
    linarith only [he,hs]
  · simp [h]
  · obtain ⟨c,hc,he⟩ := secant_P m hk ht h
    have hs := mul_le_mul_of_nonneg_right (anti (ht.trans hc.1.le) hc.2.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ ht h.le (k-1)))
    unfold q at hs
    linarith only [he,hs]

theorem tangent_P (m : ℕ) (hk : 2 ≤ k) {x t : ℝ} (hx : 0 < x) (_hx1 : x < 1)
    (ht : 0 < t) (_ht1 : t < 1) :
    gainP m k t ≤ gainP m k x + (1-x-((m:ℝ)/k+1)*x^k)*(t^(k-1)-x^(k-1)) :=
  tangent_P_nonneg m hk hx.le ht.le

end F6
