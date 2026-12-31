import Saturation
open Polynomial Finset F6.Saturation

#print axioms F6.Saturation.ladder_mul
#print axioms F6.Saturation.ladder_pow
#print axioms F6.Saturation.binomial_coeff
#print axioms F6.Saturation.distinct
#print axioms F6.Saturation.finite_equalities
#print axioms F6.Saturation.interval_obstruction
#check F6.Saturation.ladder_mul
#check F6.Saturation.ladder_pow
#check F6.Saturation.binomial_coeff
#check F6.Saturation.distinct
#check F6.Saturation.finite_equalities
#check F6.Saturation.interval_obstruction

-- The smallest admissible pair already shows the obstruction.
example (c : ℝ) :
    ¬ ∀ x : ℝ, 0 < x → x < 1 → (1+x)^2 = c * (1+x^2) := by
  simpa [sum_range_succ] using interval_obstruction (k:=2) (N:=2)
    (by decide) (by decide) c (show (0:ℝ) < 1 from zero_lt_one)

-- If N = 1, the proposed identity with c = 1 holds everywhere.
example (k : ℕ) (x : ℝ) :
    (∑ j ∈ range 1, x^(j*(k-1)))^k = 1 * (1+x^k)^((1-1)*(k-1)) := by
  simp

-- At d = k, the same general identity holds with N = 2 and c = 1.
example (k : ℕ) (x : ℝ) :
    (∑ j ∈ range 2, x^(j*k))^k = 1 * (1+x^k)^((2-1)*k) := by
  simp [sum_range_succ]

#print axioms F6.Saturation.flow_power
#print axioms F6.Saturation.no_flat_flow
#print axioms F6.Saturation.strict_of_saturated
#check F6.Saturation.flow_power
#check F6.Saturation.no_flat_flow
#check F6.Saturation.strict_of_saturated
