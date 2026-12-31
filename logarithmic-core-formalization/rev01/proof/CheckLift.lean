import Lift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Exact controls for the child-size inequality. -/
namespace F6.Lift
open Finset

private theorem two (w : ℝ) : g w 2 = 1 + w := by
  rw [show 2 = (1:ℕ)+1 by rfl, g_append, g_one, pow_one, mul_one]

private theorem three (w : ℝ) : g w 3 = 1 + w + w^2 := by
  rw [show 3 = (2:ℕ)+1 by rfl, g_append, two, g_one, mul_one]

private theorem four (w : ℝ) : g w 4 = 1 + w + w^2 + w^3 := by
  rw [show 4 = (3:ℕ)+1 by rfl, g_append, three, g_one, mul_one]

private def n (i : Fin 2) : ℕ := if i = 0 then 1 else 2
private noncomputable def h (i : Fin 2) : ℝ := if i = 0 then 1 else 1/2

theorem unequal_children :
    g (1/2) (∑ i, n i) ≤ ∑ i, h i * g (1/2) (n i) := by
  apply numeric_split (by norm_num) (by norm_num) (by decide) (by decide)
  · intro i
    unfold h
    split <;> norm_num
  · norm_num [Fin.sum_univ_two, h, two]

theorem sharp :
    g (1/2) (∑ i, n i) = ∑ i, h i * g (1/2) (n i) := by
  norm_num [Fin.sum_univ_two, h, n, g_one, two, three]

/-- All three coefficients are positive and at most one. The sum is exact,
but the coefficient 1/8 is below the required 1/4. -/
theorem floor_needed :
    g (1/2) 3 = (7:ℝ)/8 + 3/4 + 1/8 ∧
    (7:ℝ)/8 * g (1/2) 1 + 3/4 * g (1/2) 1 + 1/8 * g (1/2) 2 < g (1/2) 4 := by
  norm_num [g_one, two, three, four]

theorem sum_needed :
    (1:ℝ)/2 * g (1/2) 1 + 1/2 * g (1/2) 1 < g (1/2) 2 := by
  norm_num [g_one, two]

theorem positive_size_needed :
    g (1/2) 2 = 1 + 1/2 ∧
    1 * g (1/2) 0 + 1/2 * g (1/2) 1 < g (1/2) 1 := by
  norm_num [g_zero, g_one, two]

theorem upper_limit_needed :
    g 2 2 ≤ 2 + 2 ∧ 2 * g 2 2 + 2 * g 2 2 < g 2 4 := by
  norm_num [two, four]

#print axioms g_append
#print axioms g_subadd
#print axioms g_sum
#print axioms split_with_excess
#print axioms numeric_split
#print axioms unequal_children
#print axioms sharp
#print axioms floor_needed
#print axioms sum_needed
#print axioms positive_size_needed
#print axioms upper_limit_needed
#check split_with_excess
#check numeric_split
end F6.Lift
