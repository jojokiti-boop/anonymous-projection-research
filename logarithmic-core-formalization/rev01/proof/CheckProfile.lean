import Kraft

/-! A complete three-label nonuniform profile with two edges (0,1), (1,2).
The inequalities below hold at every real threshold, including ties.
This is a test of the Profile interface and of the finite tree transfer. -/

namespace F6.TestProfile
open Finset

def D (v : Fin 3) : ℕ := if v = 1 then 2 else 1
def b (v : Fin 3) : ℕ := if v = 1 then 0 else 1
def tip (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2
def unitAt (a v : Fin 3) : ℕ := if a = v then 1 else 0
def A (i : Fin 2) (v : Fin 3) := unitAt 1 v + unitAt (tip i) v
def z (i : Fin 2) (s : Finset (Fin 3)) := ∑ v ∈ s, unitAt (tip i) v

theorem center_shift {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (i : Fin 2) :
    t^2 * score 2 D b t 1 ≤ score 2 D b t (tip i) := by
  have hd : ∀ j, D (tip j) = 1 := by decide
  have hb : ∀ j, b (tip j) = 1 := by decide
  simp only [score, hd i, hb i, show D 1 = 2 by rfl, show b 1 = 0 by rfl,
    pow_zero, pow_one, one_mul]
  apply mul_le_mul
  · rw [sq]; exact mul_le_of_le_one_right ht.le ht1.le
  · exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg t)) (by norm_num)
  · positivity
  · exact ht.le

private theorem pick (a : Fin 3) (s : Finset (Fin 3)) :
    (∑ v ∈ s, unitAt a v) = if a ∈ s then 1 else 0 := by
  simp [unitAt]

theorem budgets {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    RowBudget 2 D b (t^2) (score 2 D b t) := by
  refine ⟨A, z, ?_, ?_, ?_⟩
  · have h : ∀ v, D v = A 0 v + A 1 v := by decide
    intro v
    rw [Fin.sum_univ_two]
    exact h v
  · have h : ∀ v, unitAt (tip 0) v + unitAt (tip 1) v = b v := by decide
    intro s
    unfold z
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl (fun v _ => by rw [Fin.sum_univ_two, h v]))
  · intro y _ i
    let S := univ.filter (fun v => y ≤ score 2 D b t v)
    let T := univ.filter (fun v => y ≤ t^2 * score 2 D b t v)
    have hc : (1 : Fin 3) ∈ T → tip i ∈ S := by
      intro hm
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.trans (center_shift ht ht1 i)⟩
    change (∑ v ∈ T, A i v) ≤ z i S + z i T
    unfold A z
    rw [sum_add_distrib, pick, pick, pick]
    apply Nat.add_le_add_right
    by_cases h : (1 : Fin 3) ∈ T
    · simp [h, hc h]
    · simp [h]

theorem path_profile : Profile 2 2 D := by
  classical
  refine ⟨by decide, {b}, singleton_nonempty b, ?_, ?_⟩
  · intro c hc
    rw [mem_singleton] at hc
    subst c
    exact ⟨1, 0, by decide, rfl, by decide⟩
  · intro t ht ht1
    refine ⟨b, mem_singleton_self _, ?_, budgets ht ht1⟩
    intro c hc y _
    rw [mem_singleton.mp hc]

theorem path_strict : 1 < ∑ v : Fin 3, (2:ℝ)^(-(D v:ℝ)/(2:ℝ)) := by
  simpa only [Nat.cast_ofNat] using kraft_strict (by decide) path_profile

/-- A genuine impossibility statement for a profile on two labels at equality. -/
theorem forbidden : ¬ Profile 2 2 (fun _ : Fin 2 => 2) := by
  intro p
  have h := kraft_strict (by decide) p
  norm_num [Fin.sum_univ_two, Real.rpow_neg_one] at h

open Transfer
def children : List Child :=
  [⟨[0], false, [[0]]⟩, ⟨[0,1], false, [[0,1]]⟩, ⟨[1], false, [[1]]⟩]

theorem path_tree : Certified 2 2 [] [[0],[0,1],[1]] true := by
  apply Certified.split children
  · have h : (fun i : Fin children.length => (children.get i).rows.length) = D := by
      funext i
      exact (show ∀ j : Fin children.length, (children.get j).rows.length = D j by decide) i
    rw [h]
    exact path_profile
  · intro c hc
    simp [children] at hc
    rcases hc with rfl | rfl | rfl <;> exact Certified.leaf (by decide) (by simp)

theorem transferred :
    1 < (([[0],[0,1],[1]] : Leaves).map (fun I => (2:ℝ)^(-(I.length:ℝ)/(2:ℝ)))).sum := by
  simpa only [Nat.cast_ofNat] using heterogeneous (by decide) path_tree

#print axioms center_shift
#print axioms budgets
#print axioms path_profile
#print axioms path_strict
#print axioms forbidden
#print axioms path_tree
#print axioms transferred
end F6.TestProfile
