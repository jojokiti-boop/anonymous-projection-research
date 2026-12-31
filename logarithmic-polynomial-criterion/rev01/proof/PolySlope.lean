import Window

/-!
An explicit polynomial minorant for a clipped derivative contribution.
The argument permits a negative value of the polynomial at the endpoint.
-/
noncomputable section
namespace F6
variable {k m D d j : ℕ} {x : ℝ}

/-- The sequence j x^j decreases weakly from j=1 for x at most one half. -/
theorem index_power (hx : 0 < x) (half : x ≤ 1/2) (hj : 1 ≤ j) (hjd : j ≤ d) :
    (d:ℝ)*x^d ≤ (j:ℝ)*x^j := by
  induction d, hjd using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have hd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (hj.trans h)
    have hstep : ((d:ℝ)+1)*x ≤ (d:ℝ) := by
      linarith only [hd,mul_le_mul_of_nonneg_left half (show 0 ≤ (d:ℝ)+1 by positivity)]
    calc
      _ = ((d:ℝ)+1)*x*x^d := by rw [Nat.cast_succ,pow_succ']; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hstep (pow_nonneg hx.le _)).trans ih

/-- A tangent bound obtained from log(1+t) ≤ t and exp(u) ≥ 1+u. -/
theorem attenuation_lower (hx : 0 < x) (hD : D ≤ m) :
    1 - ((m:ℝ)/k)*x^k ≤ (1+x^k)^(-(D:ℝ)/(k:ℝ)) := by
  have mono : (1+x^k)^(-(m:ℝ)/(k:ℝ)) ≤ (1+x^k)^(-(D:ℝ)/(k:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (pow_nonneg hx.le k))
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hD)) (by positivity))
  apply le_trans _ mono
  rw [Real.rpow_def_of_pos (by positivity)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hl : Real.log (1+x^k) ≤ x^k := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x^k)]
  rw [neg_div]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ)/k)]

/-- The bound is valid even when 1-x-(p+1)t is negative. -/
theorem clear_positive_denominator {p t y : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hy : 1-p*t ≤ y) :
    (1-x-(p+1)*t)*(1+t) ≤ y-x := by
  have h : 0 ≤ t*(x+(p+1)*t) := by positivity
  linarith only [h,hy]

theorem poly_slope (hk : 2 ≤ k) (hx : 0 < x) (half : x ≤ 1/2)
    (hj : 1 ≤ j) (hjk : j ≤ k-1) (hD : D ≤ m) :
    ((k-1:ℕ):ℝ)*x^(k-1)*(1-x-((m:ℝ)/k+1)*x^k) ≤
      (j:ℝ)*(x^j*(1+x^k)^(-(D:ℝ)/(k:ℝ)) - x^k)/(1+x^k) := by
  let y := (1+x^k)^(-(D:ℝ)/(k:ℝ))
  have hy : 0 ≤ y := by unfold y; positivity
  have ht := clear_positive_denominator hx (pow_nonneg hx.le k)
    (by positivity : 0 ≤ (m:ℝ)/k) (attenuation_lower hx hD)
  have hl := mul_le_mul_of_nonneg_right (index_power hx half hj hjk) hy
  have hr := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk : (j:ℝ) ≤ ((k-1:ℕ):ℝ))
    (pow_nonneg hx.le k)
  have he : x^(k-1)*x=x^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+x^k)).mpr
  rw [mul_assoc _ (1-x-((m:ℝ)/k+1)*x^k)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((k-1:ℕ):ℝ)*x^(k-1))).trans ?_
  change ((k-1:ℕ):ℝ)*x^(k-1)*(y-x) ≤ (j:ℝ)*(x^j*y-x^k)
  rw [mul_sub,mul_assoc _ (x^(k-1)) x,he,mul_sub,← mul_assoc]
  exact sub_le_sub hl hr
end F6
