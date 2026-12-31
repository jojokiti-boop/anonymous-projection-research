import JetTarget
import Chart
import Second
open Module LinearMap
namespace F19

theorem jetClaim : JetClaim := by
  intro K X W H _ _ _ _ _ _ _ _ _ _ P a R data v x hx
  obtain ⟨back,base,chart⟩ := data
  let D := R.comp (P v)
  have maxrank := (chart a (base ▸ one_ne_zero)).1
  have bound (t : K) : finrank K (range (t • P a - P v)) ≤ finrank K (range (P a)) := by
    have e : P (t • a - v) = t • P a - P v := by rw [map_sub,map_smul]
    rw [← e]
    exact maxrank _
  have prolong (z : X) (hz : ∀ t : K, P v z ∈ range (t • P a - P v)) :
      P a (D z) = P v z := by
    obtain ⟨u,hu⟩ := pencilInfinity (P a) (P v) bound (P v z) hz
    change P a (R (P v z)) = P v z
    rw [← hu,back]
  have common (n : ℕ) : ∀ t : K, P v ((D ^ n) x) ∈ range (t • P a - P v) := by
    induction n with
    | zero =>
      apply pencilStep
      rw [pow_zero,Module.End.one_apply,hx]
      intro t
      exact Submodule.zero_mem _
    | succ n ih =>
      apply pencilStep
      rw [pow_succ',Module.End.mul_apply,prolong _ ih]
      exact ih
  constructor
  · intro n
    rw [pow_succ',Module.End.mul_apply]
    exact prolong _ (common n)
  intro t ht
  let y := adjInv (chartMap P a R (a + t • v)) x
  obtain ⟨sol,inverse⟩ := (chart _ ht).2.1 x hx
  have step : y = x + (-t) • D y := by
    change y - R (P a y - P (a + t • v) y) = x at inverse
    rw [map_add,map_smul,add_apply,smul_apply,sub_add_cancel_left,map_neg,
      map_smul,sub_neg_eq_add] at inverse
    rw [neg_smul,← sub_eq_add_neg]
    exact eq_sub_iff_add_eq.mpr inverse
  refine ⟨sol,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have tail : (-t)^n • ((D ^ n) y) =
        (-t)^n • ((D ^ n) x) + (-t)^(n+1) • ((D ^ (n+1)) y) := by
      have h := congrArg (fun z => (-t)^n • ((D ^ n) z)) step
      rw [pow_succ D, Module.End.mul_apply, pow_succ (-t)]
      simpa only [map_add,map_smul,smul_add,smul_smul] using h
    rw [Finset.sum_range_succ, add_assoc, ← tail]
    exact ih

end F19
