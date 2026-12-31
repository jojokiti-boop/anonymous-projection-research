import Slope
import Mathlib.Tactic.NormNum

namespace F6

/- Zero exponent and zero incidence are allowed. -/
example : HasDerivAt (branch 1 (fun _ : Unit => 0) (fun _ => 0)) 0 1 := by
  simpa using branch_deriv (fun _ : Unit => 0) (fun _ => 0) (k:=1)
    (t:=1) (by decide) (by norm_num)

/- A branch need not be nondecreasing without the incidence condition. -/
example : HasDerivAt (branch 1 (fun _ : Unit => 1) (fun _ => 0)) (-(1/4)) 1 := by
  have h := branch_deriv (fun _ : Unit => 1) (fun _ => 0) (k:=1)
    (t:=1) (by decide) (by norm_num)
  norm_num [Real.rpow_neg_one] at h ⊢
  exact h

#print axioms branch_one
#print axioms branch_one_eq
#print axioms branch_continuous
#print axioms term_deriv
#print axioms branch_deriv
#print axioms slope
#check slope
end F6
