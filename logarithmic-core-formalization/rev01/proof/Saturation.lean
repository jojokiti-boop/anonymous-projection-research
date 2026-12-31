import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Restart

/-!
# Coefficient obstruction to saturation on an interval

This is independent of the analytic rigidity proof. Once a proposed equality
has been reduced to a constant multiple of a power of 1 + X^k, comparison in
degree d with 0 < d < k suffices. There is no assumption on that constant or
on the exponent of the binomial.
-/
noncomputable section
namespace F6.Saturation
open Polynomial Finset

variable {R : Type} [CommSemiring R] {d k N : ℕ}

/-- The two lowest relevant coefficients under multiplication by the ladder. -/
theorem ladder_mul (p : R[X]) (hd : 0 < d) (hN : 2 ≤ N) :
    (p * ∑ j ∈ range N, X^(j*d)).coeff 0 = p.coeff 0 ∧
    (p * ∑ j ∈ range N, X^(j*d)).coeff d = p.coeff d + p.coeff 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [sum_range_succ,mul_add,coeff_mul_X_pow',hd.ne]
  | succ N hN ih =>
    have h : d < N*d := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < N by omega) hd
    have h' := hd.trans h
    rw [sum_range_succ,mul_add,coeff_add,coeff_add,ih.1,ih.2,
      coeff_mul_X_pow',coeff_mul_X_pow',if_neg h'.not_ge,if_neg h.not_ge]
    simp

/-- The constant coefficient is 1 and the coefficient of X^d counts the
choice of a single factor from which to take X^d. -/
theorem ladder_pow (R : Type) [CommSemiring R] (hd : 0 < d) (hN : 2 ≤ N) (r : ℕ) :
    ((∑ j ∈ range N, (X : R[X])^(j*d))^r).coeff 0 = 1 ∧
    ((∑ j ∈ range N, (X : R[X])^(j*d))^r).coeff d = (r : R) := by
  induction r with
  | zero => simp [coeff_one,hd.ne']
  | succ r ih =>
    rw [pow_succ]
    have h := ladder_mul ((∑ j ∈ range N, (X : R[X])^(j*d))^r) hd hN
    rw [h.1,h.2,ih.1,ih.2,Nat.cast_succ]
    exact ⟨rfl,rfl⟩

theorem binomial_coeff (c : R) (hd : 0 < d) (hdk : d < k) (m : ℕ) :
    (C c * (1 + X^k)^m).coeff d = 0 := by
  induction m with
  | zero => simp [coeff_C,hd.ne']
  | succ m ih =>
    rw [pow_succ,← mul_assoc,mul_add,mul_one,coeff_add,ih,coeff_mul_X_pow',if_neg hdk.not_ge,
      add_zero]

theorem distinct [CharZero R] (hd : 0 < d) (hdk : d < k) (hN : 2 ≤ N) (c : R) (m : ℕ) :
    (∑ j ∈ range N, (X : R[X])^(j*d))^k ≠ C c * (1 + X^k)^m := by
  intro e
  have h := congrArg (fun p : R[X] => p.coeff d) e
  change ((∑ j ∈ range N, (X : R[X])^(j*d))^k).coeff d =
    (C c * (1 + X^k)^m).coeff d at h
  rw [(ladder_pow R hd hN k).2,binomial_coeff c hd hdk] at h
  exact (Nat.cast_ne_zero.mpr (hd.trans hdk).ne') h

theorem finite_equalities (hd : 0 < d) (hdk : d < k) (hN : 2 ≤ N) (c : ℝ) (m : ℕ) :
    {x : ℝ | (∑ j ∈ range N, x^(j*d))^k = c * (1 + x^k)^m}.Finite := by
  by_contra h
  apply distinct hd hdk hN c m
  apply Polynomial.eq_of_infinite_eval_eq
  simpa only [eval_pow,eval_finset_sum,eval_X,eval_mul,eval_C,eval_add,eval_one] using
    (show Set.Infinite _ from h)

/-- Specialization to the equality branch with d = k − 1 and full degree.
A nonempty open interval of equality would already be impossible. -/
theorem interval_obstruction (hk : 2 ≤ k) (hN : 2 ≤ N) (c : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ ∀ x : ℝ, a < x → x < b →
      (∑ j ∈ range N, x^(j*(k-1)))^k = c * (1 + x^k)^((N-1)*(k-1)) := by
  intro h
  have hf := finite_equalities (d := k-1) (k := k) (by omega) (by omega) hN c ((N-1)*(k-1))
  exact (Set.Ioo_infinite hab) (hf.subset (fun x hx => h x hx.1 hx.2))


/-- Remove the common fractional power from a saturated branch of the
actual restarted flow. -/
theorem flow_power {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hk : 2 ≤ k) (N d m : ℕ) :
    (Restart.flow k (fun _ : Fin N => m) a (fun j => j.val*d) x)^k =
      (∑ j ∈ range N, x^(j*d))^k * ((1+x^k)^m)⁻¹ * (1+a^k)^m := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : 0 ≤ 1+x^k := by positivity
  have hv : 0 ≤ 1+a^k := by positivity
  unfold Restart.flow Restart.value Restart.mass
  rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => x^(j*d)),mul_pow,mul_pow,
    ← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv,
    div_mul_cancel₀ _ hk',div_mul_cancel₀ _ hk',
    Real.rpow_neg hu,Real.rpow_natCast,Real.rpow_natCast,mul_assoc]

/-- The saturated branch cannot stay at a single level even after the
starting point and the common row count are chosen arbitrarily. -/
theorem no_flat_flow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hk : 2 ≤ k)
    (hN : 2 ≤ N) (m : ℕ) (c : ℝ) :
    ¬ ∀ x : ℝ, a < x → x < b →
      Restart.flow k (fun _ : Fin N => m) a (fun j => j.val*(k-1)) x = c := by
  intro h
  have hf := finite_equalities (d:=k-1) (k:=k) (by omega) (by omega) hN (c^k/(1+a^k)^m) m
  apply Set.Ioo_infinite hab
  apply hf.subset
  intro x hx
  have hx' : 0 < x := ha.trans_lt hx.1
  have he := flow_power ha hx' hk N (k-1) m
  rw [h x hx.1 hx.2] at he
  change (∑ j ∈ range N, x^(j*(k-1)))^k = c^k/(1+a^k)^m * (1+x^k)^m
  have hu : (1+x^k)^m ≠ 0 := by positivity
  have hv : (1+a^k)^m ≠ 0 := by positivity
  rw [he,mul_div_cancel_right₀ _ hv,mul_assoc,inv_mul_cancel₀ hu,mul_one]

/-- Conditional endpoint step. A nondecreasing minimum that agrees with
the saturated branch inside the interval must strictly increase. -/
theorem strict_of_saturated {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hk : 2 ≤ k)
    (hN : 2 ≤ N) (m : ℕ) {H : ℝ → ℝ} (hm : MonotoneOn H (Set.Icc a b))
    (he : ∀ x : ℝ, a < x → x < b →
      H x = Restart.flow k (fun _ : Fin N => m) a (fun j => j.val*(k-1)) x) :
    H a < H b := by
  by_contra! h
  apply no_flat_flow ha hab hk hN m (H a)
  intro x hax hxb
  have hmem : x ∈ Set.Icc a b := ⟨hax.le,hxb.le⟩
  rw [← he x hax hxb]
  exact le_antisymm ((hm hmem (Set.right_mem_Icc.mpr hab.le) hxb.le).trans h)
    (hm (Set.left_mem_Icc.mpr hab.le) hmem hax.le)

end F6.Saturation
