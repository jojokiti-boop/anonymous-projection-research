import Window

/-!
A finite comparison for seventeen planar points. The small parameter
range uses a completed square. The other range uses three doublings
of geometric sums and a monotonicity comparison at length seventeen.
-/
noncomputable section
namespace F6.Geo
open Finset F6.Lift
variable {a : ℝ}

theorem seventeen_low (ha : 0 < a) (h : a ≤ 3/4) :
    16*g a 34 < 17*(1+a^2)^5 := by
  have h1 : 0 < 1-a := by linarith
  have c : 16 < 17*(1+5*a^2)*(1-a) := by
    have hc : 0 ≤ 85*(3/4-a)*(a-1/8)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (sq_nonneg _)
    linarith only [hc,ha]
  have bn : 1+5*a^2 ≤ (1+a^2)^5 := by
    simpa using one_add_mul_le_pow (show -2 ≤ a^2 by nlinarith) 5
  apply lt_of_mul_lt_mul_right _ h1.le
  have hg : g a 34 * (a-1) = a^34 - 1 := geom_sum_mul a 34
  calc
    _ ≤ 16 := by linarith only [hg,pow_nonneg ha.le 34]
    _ < _ := c.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bn (by norm_num)) h1.le)

theorem seventeen_high (h : 3/4 ≤ a) (ha1 : a < 1) :
    16*g a 34 < 17*(1+a^2)^5 := by
  have ha : 0 < a := by linarith
  have c : (1+a)*(1+a^4) < (1+a^2)^2 := by
    have hc : 0 < a+a^2+a^3-1 := by nlinarith [pow_pos ha 3]
    have z := mul_pos (mul_pos ha (sub_pos.mpr ha1)) hc
    linarith only [z]
  have hd (n : ℕ) : g a (n+n) = (1+a^n)*g a n := by
    rw [g_append,add_mul,one_mul]
  have h8 : g a 8 < (1+a^2)^3 := by
    rw [hd 4,hd 2,hd 1,g_one,pow_one]
    linarith only [mul_lt_mul_of_pos_right c (by positivity : 0 < 1+a^2)]
  have h16 : g a 16 < (1+a^2)^4 := by
    rw [hd 8,pow_succ' _ 3]
    exact (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (pow_le_pow_of_le_one ha.le ha1.le (by decide : 2 ≤ 8)))
      (g_nonneg ha.le 8)).trans_lt (mul_lt_mul_of_pos_left h8 (by positivity))
  have last : 16*a^16 ≤ g a 16 := by
    have hh : ∑ _i ∈ range 16, a^16 ≤ g a 16 :=
      sum_le_sum (fun i hi => pow_le_pow_of_le_one ha.le ha1.le (mem_range.mp hi).le)
    simpa using hh
  have h17 : 16*g a 17 < 17*(1+a^2)^4 := by
    rw [g_append a 16 1,g_one]
    linarith
  rw [hd 17]
  have hh := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) (pow_le_pow_of_le_one ha.le ha1.le (by decide : 2 ≤ 17)))
    (g_nonneg ha.le 17)
  linarith only [hh,mul_lt_mul_of_pos_left h17 (by positivity : 0 < 1+a^2)]

theorem seventeen_polynomial (ha : 0 < a) (ha1 : a < 1) :
    0 < 34*(1+a^2)^5 - 32*g a 34 := by
  rcases le_total a (3/4) with h|h
  · linarith only [seventeen_low ha h]
  · linarith only [seventeen_high h ha1]

theorem seventeen_old_fails (ha : 0 < a) (ha1 : a < 1) :
    ¬ ((2*17:ℕ):ℝ)*(rootBase 2 a)^10 ≤ g (a^(2-1:ℕ)) (2*17) := by
  rw [base_power (by decide) ha, show ((10:ℕ):ℝ)/((2:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num
  linarith only [seventeen_polynomial ha ha1]

theorem seventeen : Separates 10 2 17 := by
  have inv (z : ℝ) (hz : 0 ≤ z) :
      z^(-((10:ℕ):ℝ)/((2:ℕ):ℝ)) = (z^5)⁻¹ := by
    rw [show -((10:ℕ):ℝ)/((2:ℕ):ℝ) = -((5:ℕ):ℝ) by norm_num,
      Real.rpow_neg hz,Real.rpow_natCast]
  refine separate_window (T:=1/4) (a:=1/32) (C:=2/5) (Y:=7/10)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ ?_
  · rw [inv _ (by norm_num)]
    norm_num
  · rw [inv _ (by norm_num)]
    norm_num
  rw [base_pow]
  change ((2*17:ℕ):ℝ)*(2:ℝ)^(-((10:ℕ):ℝ)/((2:ℕ):ℝ)) < _
  rw [inv _ (by norm_num)]
  norm_num

end F6.Geo
