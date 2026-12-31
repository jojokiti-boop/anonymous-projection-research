import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The fixed-pivot branch and the incidence condition giving a
nonnegative derivative. Only the evaluation point is required positive.
Zero pivot exponents and zero incidences are allowed. -/
noncomputable section
namespace F6

variable {ι : Type} [Fintype ι]

def branch (k : ℕ) (D b : ι → ℕ) (t : ℝ) : ℝ :=
  ∑ v, t ^ b v * (1+t^k) ^ (-(D v : ℝ)/(k:ℝ))

theorem branch_continuous (k : ℕ) (D b : ι → ℕ) :
    ContinuousOn (branch k D b) (Set.Ioi 0) := by
  unfold branch
  refine continuousOn_finset_sum _ fun v _ => ?_
  have hbase : ContinuousOn (fun t : ℝ => 1 + t^k) (Set.Ioi 0) :=
    (continuous_const.add (continuous_id.pow k)).continuousOn
  refine (continuous_id.pow (b v)).continuousOn.mul (hbase.rpow_const ?_)
  intro t ht
  exact Or.inl (ne_of_gt (add_pos zero_lt_one (pow_pos (Set.mem_Ioi.mp ht) k)))

theorem branch_one (k : ℕ) (D b : ι → ℕ) :
    branch k D b 1 = ∑ v, (2 : ℝ) ^ (-(D v : ℝ)/(k:ℝ)) := by
  simp only [branch, one_pow, one_mul, one_add_one_eq_two]

theorem branch_one_eq (k : ℕ) (D b c : ι → ℕ) :
    branch k D b 1 = branch k D c 1 := by
  rw [branch_one, branch_one]

private theorem natSlope (a : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ a) ((a:ℝ) * (t^a / t)) t := by
  have h := Real.hasDerivAt_rpow_const (x := t) (p := (a:ℝ)) (Or.inl ht.ne')
  simpa only [Real.rpow_sub_one ht.ne', Real.rpow_natCast] using h

theorem term_deriv {k : ℕ} (D b : ℕ) {t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ b * (1+x^k) ^ (-(D : ℝ)/(k:ℝ)))
      ((((b : ℝ) - (t^k/(1+t^k)) * (D : ℝ)) *
        (t ^ b * (1+t^k) ^ (-(D : ℝ)/(k:ℝ)))) / t) t := by
  have hbase : 0 < 1 + t^k := add_pos zero_lt_one (pow_pos ht k)
  have hkn : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h := ((natSlope k ht).const_add 1).rpow_const
    (p := -(D : ℝ)/(k:ℝ)) (Or.inl hbase.ne')
  have hp := (natSlope b ht).fun_mul h
  rw [Real.rpow_sub_one hbase.ne'] at hp
  convert hp using 1
  field_simp
  ring

theorem branch_deriv {k : ℕ} (D b : ι → ℕ) {t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (branch k D b)
      ((∑ v, ((b v : ℝ) - (t^k/(1+t^k)) * (D v : ℝ)) *
        (t ^ b v * (1+t^k) ^ (-(D v : ℝ)/(k:ℝ)))) / t) t := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  unfold branch
  refine HasDerivAt.fun_sum (fun v _ => ?_)
  rw [← div_eq_mul_inv]
  exact term_deriv (D v) (b v) hk ht

theorem slope {k : ℕ} {D b : ι → ℕ} {t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hs : 0 ≤ ∑ v, ((b v : ℝ) - (t^k/(1+t^k)) * (D v : ℝ)) *
      (t ^ b v * (1+t^k) ^ (-(D v : ℝ)/(k:ℝ)))) :
    ∃ r : ℝ, 0 ≤ r ∧ HasDerivAt (branch k D b) r t :=
  ⟨_, div_nonneg hs ht.le, branch_deriv D b hk ht⟩

end F6
