import PolynomialTest
noncomputable section
namespace F6.Geo
variable {k m n : ℕ} {c : ℝ}

theorem dyadic_test (hk : 2 ≤ k) (hc : 0 ≤ c)
    (h : ((2*n:ℕ):ℝ)^k < (2:ℝ)^m*c^k) :
    ((2*n:ℕ):ℝ)*(base k)^m < c := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he : ((base k)^m)^k = ((2:ℝ)^m)⁻¹ := by
    rw [base_pow]
    change ((2:ℝ)^(-((m:ℝ))/(k:ℝ)))^k = _
    rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ hk',
      Real.rpow_neg (by norm_num),Real.rpow_natCast]
  by_contra! hbad
  have hle := pow_le_pow_left₀ hc hbad k
  rw [mul_pow,he,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at hle
  exact (not_lt.mpr hle) h
end F6.Geo
