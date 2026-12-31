import Layer

/-!
# From local integer nullity estimates to the global weighted sum

A i v is the incidence of label v with row i, normally zero or one.
z i s is the nullity of row i's matrix restricted to labels s.
The geometric proofs of the two budgets are separate hypotheses.
-/

namespace F6
open Finset
variable {ι : Type} [Fintype ι]

def RowBudget (m : ℕ) (D b : ι → ℕ) (u : ℝ) (w : ι → ℝ) : Prop :=
  ∃ (A : Fin m → ι → ℕ) (z : Fin m → Finset ι → ℕ),
    (∀ v, D v = ∑ i, A i v) ∧
    (∀ s : Finset ι, ∑ i, z i s ≤ ∑ v ∈ s, b v) ∧
    (∀ y : ℝ, 0 < y → ∀ i,
      let S := univ.filter (fun v => y ≤ w v)
      let T := univ.filter (fun v => y ≤ u*w v)
      ∑ v ∈ T, A i v ≤ z i S + z i T)

theorem threshold_of_nullities {m : ℕ} {D b : ι → ℕ} {u : ℝ} {w : ι → ℝ}
    (hr : RowBudget m D b u w) (y : ℝ) (hy : 0 < y) :
    (∑ v, if y ≤ u*w v then (D v : ℝ) else 0) ≤
      (∑ v, if y ≤ w v then (b v : ℝ) else 0) +
      (∑ v, if y ≤ u*w v then (b v : ℝ) else 0) := by
  obtain ⟨A,z,hD,hcap,hgain⟩ := hr
  let S := univ.filter (fun v => y ≤ w v)
  let T := univ.filter (fun v => y ≤ u*w v)
  have h : (∑ v ∈ T, D v) ≤ (∑ v ∈ S, b v) + ∑ v ∈ T, b v := by
    simp_rw [hD]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => hgain y hy i) ?_
    rw [sum_add_distrib]
    exact Nat.add_le_add (hcap S) (hcap T)
  unfold S T at h
  simp_rw [sum_filter] at h
  exact_mod_cast h

theorem rows {m : ℕ} {D b : ι → ℕ} {u : ℝ} {w : ι → ℝ}
    (hu : 0 < u) (hw : ∀ v, 0 < w v) (hr : RowBudget m D b u w) :
    0 ≤ ∑ v, ((b v : ℝ) - (u/(1+u)) * (D v : ℝ)) * w v :=
  layer hu hw (threshold_of_nullities hr)

end F6
