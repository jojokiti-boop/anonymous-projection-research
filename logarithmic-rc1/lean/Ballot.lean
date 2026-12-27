import Means

/-!
A ballot-path lower bound from the joint recurrence. Only degrees j with
2j ≤ b enter at time b. At odd times the first omitted coefficient is
zero, so subtracting adjacent binomial coefficients enforces the boundary.
-/

namespace Erasure
noncomputable section
open Finset

variable {m d N : ℕ}

def ballot (b j : ℕ) : ℝ :=
  ((b.choose j : ℕ) : ℝ) - (if j=0 then 0 else ((b.choose (j-1) : ℕ) : ℝ))

@[simp] theorem ballot_zero (b : ℕ) : ballot b 0 = 1 := by simp [ballot]

theorem ballot_succ (b j : ℕ) :
    ballot (b+1) (j+1) = ballot b (j+1) + ballot b j := by
  cases j <;> simp [ballot,Nat.choose_succ_succ] ; ring

theorem ballot_boundary {b j : ℕ} (h : 2*j = b+1) : ballot b j = 0 := by
  have a : b-j=j-1 := by omega
  have t := Nat.choose_symm (show j ≤ b by omega)
  rw [a] at t
  simp [ballot,t,show j ≠ 0 by omega]

theorem ballot_sum (b j : ℕ) :
    ∑ t ∈ range (j+1), ballot b t = b.choose j := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih];simp [ballot]

def pass (m d b : ℕ) := coeff m d b (b/2)

theorem coeff_ge (b : ℕ) {j : ℕ} (hj : 2*j ≤ b) :
    pass m d b ≤ coeff m d b j := by
  unfold pass coeff
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j ≤ b/2 by omega)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem pass_le (m d b : ℕ) : pass m d b ≤ 1 := by
  unfold pass coeff
  exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))

theorem ballot_bound (D : Data m d N) {a : ℕ} (ha : a ≤ m)
    (good : ∀ b < a, ∀ j, 2*j ≤ b+1 → 0 ≤ coeff m d b j) (j : ℕ) (hj : 2*j ≤ a+1) :
    ballot a j * ∏ b ∈ range a, pass m d b ≤ H D a j := by
  induction a generalizing j with
  | zero =>
    have z : j=0 := by omega
    rw [z,ballot_zero,prod_range_zero,mul_one]; exact mean_zero D ha
  | succ a ih =>
    have hl : a < m := ha
    have u : 0 ≤ pass m d a := good a (Nat.lt_succ_self _) (a/2) (by omega)
    have step (k : ℕ) (hk : 2*k ≤ a+1) :
        ballot a k * ∏ b ∈ range a, pass m d b ≤ H D a k :=
      ih (by omega) (fun b hb => good b (by omega)) k hk
    by_cases boundary : 2*j = a+1+1
    · rw [ballot_boundary boundary,zero_mul];exact mean_nonneg D ha j
    have one (k : ℕ) (hk : 2*k ≤ a+1) :
        (ballot a k * ∏ b ∈ range a, pass m d b)*pass m d a ≤
          coeff m d a k * H D a k := by
      by_cases edge : 2*k = a+1
      · rw [ballot_boundary edge,zero_mul,zero_mul]
        exact mul_nonneg (good a (by omega) k hk) (mean_nonneg D hl.le k)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (step k hk) u).trans
        (mul_le_mul_of_nonneg_right (coeff_ge a (by omega)) (mean_nonneg D hl.le k))
    cases j with
    | zero =>
      rw [ballot_zero,one_mul]
      apply le_trans _ (mean_zero D ha)
      have h := prod_le_prod (s := range (a+1))
        (f := pass m d) (g := fun _ => (1:ℝ))
        (fun b hb => good b (mem_range.mp hb) _ (by omega)) (fun b _ => pass_le m d b)
      simpa using h
    | succ j =>
      rw [ballot_succ,prod_range_succ,← mul_assoc,add_mul,add_mul]
      exact (add_le_add (one _ (by omega)) (one _ (by omega))).trans (mean_gain D hl j)

theorem middle (a : ℕ) :
    (2:ℝ)^a ≤ ((a:ℝ)+1) * (a.choose (a/2) : ℝ) := by
  have s := sum_le_sum (s := range (a+1))
    (fun i _ => Nat.choose_le_middle i a)
  rw [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul] at s
  exact_mod_cast s

/-- Ballot bound, valid at odd and even horizons. -/
theorem product_bound (D : Data m d N) {a : ℕ} (ha : a ≤ m)
    (good : ∀ b < a, ∀ j, 2*j ≤ b+1 → 0 ≤ coeff m d b j) :
    (∏ b ∈ range a, 2 * pass m d b) ≤ ((a:ℝ)+1) * (↑(a/2:ℕ)+1) * N := by
  have h := sum_le_sum (s := range (a/2+1)) (fun j hj =>
    (ballot_bound D ha good j (by rw [mem_range] at hj;omega)).trans (mean_le D ha j))
  rw [← sum_mul,ballot_sum,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at h
  have p : 0 ≤ ∏ b ∈ range a, pass m d b :=
    prod_nonneg (fun b hb => good b (mem_range.mp hb) _ (by omega))
  rw [prod_mul_distrib,prod_const,card_range,mul_assoc ((a:ℝ)+1)]
  exact (mul_le_mul_of_nonneg_right (middle a) p).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity))

theorem valid {a : ℕ} (ha : (d+1)*a ≤ m) (b : ℕ) (hb : b<a) (j : ℕ) (hj : 2*j≤b+1) :
    0 ≤ coeff m d b j := by
  rw [add_mul,one_mul] at ha
  have pos : 0 < ((m-b:ℕ):ℝ) := by exact_mod_cast (show 0 < m-b by omega)
  have h := Nat.mul_le_mul_left d (show j ≤ a by omega)
  unfold coeff
  apply sub_nonneg.mpr
  rw [div_le_iff₀ pos,one_mul]
  exact_mod_cast (show d*j ≤ m-b by omega)

theorem pair_factor {a : ℕ} (ha : (d+1)*a ≤ m) (b : ℕ) (hb : b<a) :
    2 ≤ (2 * pass m d b)*(2 * pass m d (a-1-b)) := by
  rw [add_mul,one_mul] at ha
  let c := a-1-b
  have hc : c < a := by unfold c;omega
  have hbc : b/2 + c/2 ≤ a/2 := by unfold c;omega
  have hp : 0 < ((m-a+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have z (i : ℕ) (hi : i<a) :
      (d:ℝ)*↑(i/2:ℕ)/((m-i:ℕ):ℝ) ≤ (d:ℝ)*↑(i/2:ℕ)/((m-a+1:ℕ):ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hp
      (by exact_mod_cast (show m-a+1 ≤ m-i by omega))
  have s := add_le_add (z b hb) (z c hc)
  rw [← add_div,← mul_add] at s
  have t : (d:ℝ)*(↑(b/2:ℕ)+↑(c/2:ℕ))/((m-a+1:ℕ):ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ hp (by norm_num),one_mul]
    have u := Nat.mul_le_mul_left d (show (b/2+c/2)*2 ≤ a by omega)
    rw [← Nat.mul_assoc] at u
    exact_mod_cast (show d*(b/2+c/2)*2 ≤ m-a+1 by omega)
  let f (i : ℕ) := (d:ℝ)*↑(i/2:ℕ)/((m-i:ℕ):ℝ)
  have g : f b + f c ≤ 1/2 := s.trans t
  change 2 ≤ 2*(1-f b)*(2*(1-f c))
  nlinarith [show 0 ≤ f b * f c by unfold f;positivity]

/-- A stronger exponential cut using reflected pairs of time steps.
The full product is sharper than the reflected-pair simplification. -/
theorem ballot_power (D : Data m d N) {a : ℕ} (ha : (d+1)*a ≤ m) :
    (2:ℝ)^a ≤ (((a:ℝ)+1) * (↑(a/2:ℕ)+1) * N)^2 := by
  let f (b : ℕ) := 2 * pass m d b
  have p : 0 ≤ ∏ b ∈ range a, f b := prod_nonneg
    (fun b hb => mul_nonneg (by norm_num) (valid ha b (mem_range.mp hb) _ (by omega)))
  have e : a ≤ m := by rw [add_mul,one_mul] at ha;omega
  have h := product_bound D e (valid ha)
  have low : ∏ _b ∈ range a, (2:ℝ) ≤ ∏ b ∈ range a, f b * f (a-1-b) :=
    prod_le_prod (fun _ _ => by norm_num) (fun i hi => pair_factor ha i (mem_range.mp hi))
  rw [prod_const,card_range,prod_mul_distrib,prod_range_reflect,← sq] at low
  exact low.trans (pow_le_pow_left₀ p h _)

end
end Erasure

#print axioms Erasure.ballot_power
