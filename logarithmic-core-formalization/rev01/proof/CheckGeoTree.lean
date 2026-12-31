import GeoTree
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace F6.Geo.Test
open Polynomial Finset
open F6.Lift
open scoped Classical

/-- The row is (1,X) and the second label is (X²,-X). The entire
observation is zero. At degree one the split is a genuine match,
whereas at degree two omitting agreement of the past gives a mismatch. -/
def point : Label ℚ 2 := fun j => if j = 0 then X^2 else -X
def node : Fin 1 → ℚ := fun _ => 0
def shift : Fin 1 → Fin 2 → ℚ := fun _ j => if j = 0 then 0 else 1

theorem same_row : obs node shift 0 point = obs node shift 0 0 := by
  simp [obs,node,shift,point,Fin.sum_univ_two,sq]

theorem previous : headPoly 0 point = headPoly 0 (0 : Label ℚ 2) := by
  simp [headPoly,point,Fin.sum_univ_two,coeff_X_pow]

theorem split_match : mom node 0 (headPoly 1 point) = mom node 0 (headPoly 1 (0 : Label ℚ 2)) := by
  apply leading_match _ same_row
  intro j hj
  rw [show j = 0 by omega]
  exact previous

theorem later_mismatch : mom node 0 (headPoly 2 point) ≠ mom node 0 (headPoly 2 (0 : Label ℚ 2)) := by
  simp [mom, headPoly, node, point, Fin.sum_univ_two, coeff_X_pow]

theorem distinct_at_one : headPoly 1 point ≠ headPoly 1 (0 : Label ℚ 2) := by
  intro h
  have e := congrArg (fun p : Polynomial ℚ => p.coeff (1:Fin 2).val) h
  simp only [head_coeff] at e
  norm_num [point, coeff_X_pow] at e

/-- An end-to-end non-vacuity check, including the concrete choice of
fraction fields, a strict local root count, and real multiset injectivity. -/
theorem full_small : Separates 2 2 1 := by
  have hg : Generic 2 2 2 (3/5) 0 := by
    apply generic_strict (FractionRing (Par 2 2)) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    intro s hs U hu hn hd
    have h2 : U.card = 2 := by omega
    rw [zero_sum hu]
    calc
      (1 : ℝ) < ∑ _v ∈ U, (3/5:ℝ) := by rw [sum_const,h2,nsmul_eq_mul]; norm_num
      _ ≤ _ := by
        refine sum_le_sum (fun p hp => ?_)
        have hcap := sibling_cap (k:=2) hs.injective hd hp
        rw [h2] at hcap
        have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5)
          (by norm_num : (3/5:ℝ) ≤ 1) hcap
        simpa using hpow
  apply variable_separates (by norm_num) (by norm_num) hg
  rw [zero_sum (by decide)]
  norm_num

#print axioms same_row
#print axioms previous
#print axioms split_match
#print axioms later_mismatch
#print axioms distinct_at_one
#print axioms full_small
end F6.Geo.Test

open F6.Geo
#print axioms head_degree
#print axioms head_coeff
#print axioms leading_match
#print axioms first_exists
#print axioms charge_subset
#print axioms pair_cap
#print axioms sibling_cap
#print axioms sibling_floor
#print axioms geometric_combine
#print axioms split_gap
#print axioms lift_weak
#print axioms lift_two_bases
#print axioms lift_strict
#print axioms clear_common
#print axioms source_lower
#print axioms source_strict
#print axioms profile_bound
#print axioms from_profile
#print axioms all_active_count
#print axioms source_endpoint
#print axioms specialize_mass
#print axioms generic_strict
#print axioms generic_profile
#print axioms generic_endpoint
#print axioms separate
#print axioms generic_separates
#print axioms prefix_average
#print axioms variable_separates
#check generic_strict
#check generic_profile
#check generic_separates
#check variable_separates

