import Slope
import Mathlib.Tactic.Linarith

namespace F6
open Finset
variable {ι : Type} [Fintype ι]

/-- Two different short coordinates in each prefix basis. -/
def Seeds (k : ℕ) (b : ι → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ b i = 0 ∧ b j ≤ k-1

theorem initial {k m : ℕ} {b D : ι → ℕ} (hD : ∀ v, D v ≤ m) (hb : Seeds k b)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 + a^(k-1)) * (1+a^k)^(-(m:ℝ)/(k:ℝ)) ≤ branch k D b a := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := hb
  let W (v : ι) := a ^ b v * (1+a^k) ^ (-(D v:ℝ)/(k:ℝ))
  have hbase : 1 ≤ 1+a^k := le_add_of_nonneg_right (pow_nonneg ha.le k)
  have h (v : ι) : (1+a^k)^(-(m:ℝ)/(k:ℝ)) ≤ (1+a^k)^(-(D v:ℝ)/(k:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (hD v))) (by positivity))
  calc
    _ ≤ W i + W j := by
      rw [add_mul]
      unfold W
      rw [hi,pow_zero]
      exact add_le_add (mul_le_mul_of_nonneg_left (h i) zero_le_one)
        (mul_le_mul (pow_le_pow_of_le_one ha.le ha1.le hj) (h j) (by positivity) (by positivity))
    _ = ∑ v ∈ ({i,j} : Finset ι), W v := by simp [hij]
    _ ≤ ∑ v, W v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro v _ _
      unfold W
      positivity)
    _ = _ := rfl

theorem reserve {k m : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (half : a ≤ 1/2)
    (hma : (m:ℝ)*a ≤ (k:ℝ)/2) :
    1 < (1+a^(k-1)) * (1+a^k)^(-(m:ℝ)/(k:ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+a^k by positivity)
  have hp : 0 < a^(k-1) := by positivity
  have hs : a^(k-1) < 1 := pow_lt_one₀ ha.le (by linarith) (by omega)
  have h1 : Real.log (1 + a^k) * (m:ℝ) ≤ a^(k-1) * (k:ℝ) / 2 := by
    calc
      _ ≤ a^k * (m:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = a^(k-1) * ((m:ℝ)*a) := by
        have e : a^k = a^(k-1)*a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [e]
        ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hma hp.le]
  have h2 : 1 - a^(k-1)/2 ≤ (1+a^k)^(-(m:ℝ)/(k:ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← mul_div_assoc, mul_neg]
    have he := (div_le_iff₀ hk').mpr (show Real.log (1+a^k)*(m:ℝ) ≤ a^(k-1)/2 * k by linarith)
    rw [neg_div]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+a^(k-1) by positivity)
  nlinarith [mul_pos hp (sub_pos.mpr hs)]
end F6
