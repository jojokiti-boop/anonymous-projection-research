import RealTree

namespace F6.Transfer

/- With k=2 and one incident row per leaf, two children give
2 / sqrt(2) > 1. A single split realizes this abstract certificate. -/
theorem below_threshold : Tree (dyadic 2) [] [[0],[0]] true := by
  let C : List Child := [⟨[0],false,[[0]]⟩, ⟨[0],false,[[0]]⟩]
  apply Tree.split C
  · change 1 < (dyadic 2).w 1 + ((dyadic 2).w 1 + 0)
    rw [add_zero, ← two_mul]
    by_contra! h
    have hp : 0 < (dyadic 2).w 1 := Real.rpow_pos_of_pos (by norm_num) _
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) hp.le) h 2
    have hpow := scaled_power (k:=2) (by decide) 1 2
    norm_num at hpow
    rw [hpow] at hsq
    norm_num at hsq
  · intro c hc
    simp [C] at hc
    subst c
    exact Tree.leaf (by decide) (by simp)

example : 1 < mass (dyadic 2) [[0],[0]] := strict below_threshold

/- At the equality threshold m=2, N=2, k=2 the weak test saturates. -/
theorem exact_boundary : mass (dyadic 2) [[0,1],[0,1]] = 1 := by
  norm_num [mass, dyadic, Real.rpow_neg_one]

theorem impossible_boundary : ¬ Tree (dyadic 2) [] [[0,1],[0,1]] true := by
  intro T
  exact endpoint (k:=2) (m:=2) (n:=1) (by decide) (by decide) (by decide) (by simp) T

#print axioms dyadic
#print axioms real_strict
#print axioms mass_indexed
#print axioms split_indexed
#print axioms uniform_bound
#print axioms scaled_power
#print axioms strict_count
#print axioms endpoint
#print axioms below_threshold
#print axioms exact_boundary
#print axioms impossible_boundary
#check split_indexed
#check strict_count
#check endpoint
end F6.Transfer
