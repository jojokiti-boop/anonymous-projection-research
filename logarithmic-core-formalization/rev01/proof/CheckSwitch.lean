import Kraft
/-! An exact control exercising both sides of a pivot change.
Edges 01, 02, 13, 14, 25, 26. The first edge changes owner.
D = (2,3,3,1,1,1,1). Compare the column scores
(1+t²)^(-3/2) and t*(1+t²)^(-1). Equality is admitted. -/
noncomputable section
namespace F6.Switch
open Finset

def D (v : Fin 7) : ℕ := if v = 0 then 2 else if v.val ≤ 2 then 3 else 1
def b (early : Bool) (v : Fin 7) : ℕ :=
  if v = 0 then (if early then 1 else 2) else
  if v = 1 then (if early then 1 else 0) else if v = 2 then 0 else 1

def own (e : Bool) (i : Fin 6) : Fin 7 :=
  if i = 0 then (if e then 1 else 0) else if i = 1 then 0 else i.succ
def alt (e : Bool) (i : Fin 6) : Fin 7 :=
  if i = 0 then (if e then 0 else 1) else if i = 1 then 2 else if i.val ≤ 3 then 1 else 2
def flag (x v : Fin 7) : ℕ := if x = v then 1 else 0
def A (e : Bool) (i : Fin 6) (v : Fin 7) := flag (alt e i) v + flag (own e i) v
def z (e : Bool) (i : Fin 6) (s : Finset (Fin 7)) := ∑ v ∈ s, flag (own e i) v
def Y (t : ℝ) (v : Fin 7) := (1+t^2)^(-(D v:ℝ)/((2:ℕ):ℝ))
def Wins (e : Bool) (t : ℝ) :=
  if e then t * Y t 0 ≤ Y t 1 else Y t 1 ≤ t * Y t 0

theorem control {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {e : Bool} (he : Wins e t)
    (i : Fin 6) :
    t^2 * score 2 D (b e) t (alt e i) ≤ score 2 D (b e) t (own e i) := by
  by_cases hi : e = true ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := hi
    change t * Y t 0 ≤ Y t 1 at he
    change t^2 * (t^1 * Y t 0) ≤ t^1 * Y t 1
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_right (show t^2 ≤ t by
      rw [sq]; exact mul_le_of_le_one_right ht.le ht1.le)
      (mul_nonneg ht.le (Real.rpow_pos_of_pos (by positivity) _).le)).trans
      (mul_le_mul_of_nonneg_left he ht.le)
  · have H : ∀ (u : Bool) (j : Fin 6), ¬(u = true ∧ j = 0) →
        D (own u j) ≤ D (alt u j) ∧ b u (own u j) ≤ 2 + b u (alt u j) := by decide
    obtain ⟨hD,hb⟩ := H e i hi
    unfold score
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul (pow_le_pow_of_le_one ht.le ht1.le hb)
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
        (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hD)) (by positivity)))
      (by positivity) (by positivity)

private theorem pick (a : Fin 7) (s : Finset (Fin 7)) :
    (∑ v ∈ s, flag a v) = if a ∈ s then 1 else 0 := by simp [flag]

theorem budgets {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {e : Bool} (he : Wins e t) :
    RowBudget 6 D (b e) (t^2) (score 2 D (b e) t) := by
  refine ⟨A e, z e, ?_, ?_, ?_⟩
  · have h : ∀ u v, D v = ∑ i : Fin 6, A u i v := by decide +kernel
    exact h e
  · have h : ∀ u v, (∑ i : Fin 6, flag (own u i) v) = b u v := by decide +kernel
    intro s
    unfold z
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl (fun v _ => h e v))
  · intro y _ i
    let S := univ.filter (fun v => y ≤ score 2 D (b e) t v)
    let T := univ.filter (fun v => y ≤ t^2 * score 2 D (b e) t v)
    have hc : alt e i ∈ T → own e i ∈ S := by
      intro hm
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.trans (control ht ht1 he i)⟩
    change (∑ v ∈ T, A e i v) ≤ z e i S + z e i T
    unfold A z
    rw [sum_add_distrib, pick, pick, pick]
    apply Nat.add_le_add_right
    by_cases h : alt e i ∈ T
    · simp [h, hc h]
    · simp [h]

private theorem hit_formula (t y : ℝ) (e : Bool) :
    hits 2 D (b e) t y =
      (if y ≤ Y t 0 then 1 else 0) +
      (if y ≤ (if e then Y t 1 else t * Y t 0) then 1 else 0) +
      ∑ i : Fin 5, ∑ j ∈ range (b true i.succ.succ),
        if y ≤ t^j * Y t i.succ.succ then (1:ℝ) else 0 := by
  unfold hits
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∀ u (i : Fin 5), b u i.succ.succ = b true i.succ.succ := by decide
  simp_rw [h e]
  have two (f : ℕ → ℝ) : ∑ j ∈ range 2, f j = f 0 + f 1 := by
    rw [sum_range_succ, sum_range_one]
  cases e
  · rw [show b false 0 = 2 by rfl, show b false (0 : Fin 6).succ = 0 by rfl,
      two, range_zero, sum_empty, zero_add]
    simp only [Y, pow_zero, one_mul, pow_one, Bool.false_eq_true, if_false]
  · rw [show b true 0 = 1 by rfl, show b true (0 : Fin 6).succ = 1 by rfl,
      sum_range_one, sum_range_one]
    simp only [Y, pow_zero, one_mul, if_true, add_assoc]
    rfl

theorem selection {e : Bool} {t : ℝ} (he : Wins e t) (u : Bool) (y : ℝ) :
    hits 2 D (b u) t y ≤ hits 2 D (b e) t y := by
  rw [hit_formula, hit_formula]
  apply add_le_add_right
  apply add_le_add_left
  have h : (if u then Y t 1 else t * Y t 0) ≤ (if e then Y t 1 else t * Y t 0) := by
    cases e <;> cases u <;> simp [Wins] at he ⊢ <;> exact he
  by_cases h1 : y ≤ (if u then Y t 1 else t * Y t 0)
  · rw [if_pos h1, if_pos (h1.trans h)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

theorem changing : Profile 6 2 D := by
  classical
  refine ⟨by decide, univ.image b, ⟨b true, mem_image_of_mem b (mem_univ _)⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨e, _, rfl⟩ := mem_image.mp hc
    exact ⟨2, 3, by decide, rfl, by change 1 ≤ 2-1; decide⟩
  · intro t ht ht1
    obtain ⟨e,he⟩ : ∃ e, Wins e t := by
      rcases le_total (t * Y t 0) (Y t 1) with h | h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    refine ⟨b e, mem_image_of_mem b (mem_univ _), ?_, budgets ht ht1 he⟩
    intro c hc y _
    obtain ⟨u, _, rfl⟩ := mem_image.mp hc
    exact selection he u y

/-- The pivot exchange is genuine, with both choices valid at the crossing. -/
theorem crossover {t : ℝ} (ht : 0 < t) :
    (Wins true t ↔ t^2 * (1+t^2) ≤ 1) ∧ (Wins false t ↔ 1 ≤ t^2 * (1+t^2)) := by
  have hu : 0 < 1 + t^2 := by positivity
  have hp : 0 < t * Y t 0 := mul_pos ht (Real.rpow_pos_of_pos hu _)
  have hq : 0 < Y t 1 := Real.rpow_pos_of_pos hu _
  change (t * Y t 0 ≤ Y t 1 ↔ _) ∧ (Y t 1 ≤ t * Y t 0 ↔ _)
  rw [← sq_le_sq₀ hp.le hq.le, ← sq_le_sq₀ hq.le hp.le, mul_pow]
  unfold Y
  rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_mul_natCast hu.le]
  norm_num [show D 0 = 2 by rfl, show D 1 = 3 by rfl]
  field_simp
  exact ⟨trivial, trivial⟩

theorem both_sides : (Wins true (1/2) ∧ ¬ Wins false (1/2)) ∧
    (Wins false (9/10) ∧ ¬ Wins true (9/10)) := by
  obtain ⟨h1,h2⟩ := crossover (t:=1/2) (by norm_num)
  obtain ⟨h3,h4⟩ := crossover (t:=9/10) (by norm_num)
  rw [h1,h2,h3,h4]
  norm_num

theorem tied : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Wins true t ∧ Wins false t := by
  let f (t : ℝ) := t^2 * (1+t^2)
  have hc : ContinuousOn f (Set.Icc (1/2) (9/10)) :=
    ((continuous_id.pow 2).mul (continuous_const.add (continuous_id.pow 2))).continuousOn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 9/10) hc
      (show (1:ℝ) ∈ Set.Icc (f (1/2)) (f (9/10)) by norm_num [f, Set.mem_Icc])
  have hp : 0 < t := (show (0:ℝ) < 1/2 by norm_num).trans_le ht.1
  refine ⟨t,hp,ht.2.trans_lt (by norm_num), ?_⟩
  exact ⟨(crossover hp).1.mpr he.le, (crossover hp).2.mpr he.ge⟩

theorem moving_strict : 1 < ∑ v : Fin 7, (2:ℝ)^(-(D v:ℝ)/(2:ℝ)) := by
  simpa only [Nat.cast_ofNat] using kraft_strict (by decide) changing

#print axioms moving_strict
#print axioms crossover
#print axioms both_sides
#print axioms tied

#print axioms control
#print axioms budgets
#print axioms selection
#print axioms changing
end F6.Switch
