import Finish
open Finset
open F6.Lift

namespace F6.Geo
theorem half_boundary : Separates 12 3 8 := by
  apply separate_dyadic (by decide)
  decide

theorem sample : Separates 9 2 12 := by
  refine separate_strict (a:=(1/7:ℝ)) (by decide) (by norm_num) (by norm_num) ?_
  have hq : rootBase 2 (1/7) = 5/7 := by
    have h := base_power (k:=2) (a:=(1/7:ℝ)) (by norm_num) (by norm_num) 2
    norm_num at h
    have hpos := (base_bounds (k:=2) (a:=(1/7:ℝ)) (by norm_num) (by norm_num) (by norm_num)).1
    nlinarith
  rw [hq]
  have ht := g_append (1/7:ℝ) 3 21
  have hp := g_nonneg (w:=1/7) (by norm_num) 21
  norm_num only [Nat.reduceSub, pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at ht ⊢
  rw [ht]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hp))
  norm_num [g,sum_range_succ]

#print axioms F6.Restart.flow_analytic
#print axioms F6.Restart.flat_branch
#print axioms F6.Restart.no_flat
#print axioms F6.Restart.strict_ladder
#print axioms F6.Space.F
#print axioms F6.Space.ev
#print axioms F6.Space.deg_iff
#print axioms F6.Space.factor_cut
#print axioms F6.Space.shift_mem
#print axioms F6.Space.mix
#print axioms F6.Space.pair_count
#print axioms F6.Space.rank_pair
#print axioms F6.actual_budget
#print axioms F6.Scan.profile_from_budget
#print axioms base_power
#print axioms base_bounds
#print axioms moment
#print axioms strict_generic
#print axioms dyadic_generic
#print axioms separate_strict
#print axioms separate_dyadic
#print axioms half_boundary
#print axioms sample
#check F6.actual_budget
#check moment
#check strict_generic
#check separate_strict
#check separate_dyadic
#print Separates
end F6.Geo
#print axioms F6.Geo.uniform_aux
#print axioms F6.Geo.simultaneous
#check F6.Geo.simultaneous
#print F6.Geo.Uniform
