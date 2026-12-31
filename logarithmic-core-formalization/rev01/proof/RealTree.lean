import Tree
import Slope
import Mathlib.Tactic.NormNum

noncomputable section
namespace F6.Transfer

/-- The exact weight used by the real ambient-direction transfer. -/
def dyadic (k : ℕ) : Weight ℝ where
  w n := (2 : ℝ) ^ (-(n : ℝ)/(k:ℝ))
  at_zero := by simp
  exp_add := by
    intro a b
    rw [Nat.cast_add, neg_add, add_div, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  decreasing := by
    intro a b hab
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _))
  add_zero := add_zero
  zero_add := zero_add
  add_assoc := add_assoc
  add_mono := fun h k' => add_le_add h k'
  mul_add := mul_add
  mul_zero := mul_zero
  mul_one := mul_one
  scale := fun _ _ _ h => mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (by norm_num) _)

theorem mass_formula (k : ℕ) (L : Leaves) :
    mass (dyadic k) L = (L.map (fun I => (2:ℝ) ^ (-(I.length : ℝ)/(k:ℝ)))).sum := by
  induction L with
  | nil => rfl
  | cons I Is ih => simp only [mass, ih, List.map_cons, List.sum_cons]; rfl

theorem real_strict {k : ℕ} {L : Leaves} (T : Tree (dyadic k) [] L true) :
    1 < (L.map (fun I => (2:ℝ) ^ (-(I.length : ℝ)/(k:ℝ)))).sum := by
  rw [← mass_formula]
  exact strict T


/-- Finite-index interface to the local strict inequality. -/
theorem mass_indexed (k : ℕ) (L : Leaves) :
    mass (dyadic k) L = ∑ i : Fin L.length, (2:ℝ) ^ (-((L.get i).length : ℝ)/(k:ℝ)) := by
  let f : Rows → ℝ := fun I => (2:ℝ) ^ (-(I.length : ℝ)/(k:ℝ))
  rw [mass_formula, ← List.sum_ofFn]
  change (L.map f).sum = (List.ofFn (f ∘ L.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem split_indexed {k : ℕ} {P : Rows} (C : List Child)
    (hs : 1 < ∑ i : Fin C.length, (2:ℝ) ^ (-((C.get i).rows.length : ℝ)/(k:ℝ)))
    (kids : ∀ c ∈ C, Tree (dyadic k) (P ++ c.rows) c.leaves c.splits) :
    Tree (dyadic k) P (C.flatMap Child.leaves) true := by
  apply Tree.split C _ kids
  let f : Rows → ℝ := fun I => (2:ℝ) ^ (-(I.length : ℝ)/(k:ℝ))
  rw [mass_formula, List.map_map]
  rw [← List.sum_ofFn] at hs
  change 1 < (List.ofFn ((f ∘ Child.rows) ∘ C.get)).sum at hs
  rw [← List.map_ofFn, List.ofFn_get] at hs
  exact hs

theorem uniform_bound {k m : ℕ} {L : Leaves} (hm : ∀ I ∈ L, m ≤ I.length) :
    mass (dyadic k) L ≤ (L.length : ℝ) * (dyadic k).w m := by
  induction L with
  | nil => simp [mass]
  | cons I Is ih =>
    have hhead := (dyadic k).decreasing (hm I (List.mem_cons.mpr (.inl rfl)))
    have htail := ih (fun J hJ => hm J (List.mem_cons.mpr (.inr hJ)))
    rw [mass, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ ((dyadic k).w m)]
    exact add_le_add hhead htail

theorem scaled_power {k : ℕ} (hk : 0 < k) (m N : ℕ) :
    ((N : ℝ) * (dyadic k).w m) ^ k = (N : ℝ)^k / (2:ℝ)^m := by
  have hn : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  change ((N : ℝ) * (2:ℝ) ^ (-(m : ℝ)/(k:ℝ))) ^ k = _
  rw [mul_pow, ← Real.rpow_mul_natCast h2, div_mul_cancel₀ _ hn,
      Real.rpow_neg h2, Real.rpow_natCast, div_eq_mul_inv]

/-- All-active endpoint, including equality. This implication needs strict
mass only at the root, so it also applies to partially active lower bounds. -/
theorem strict_count {k m : ℕ} {L : Leaves} (hk : 0 < k)
    (hm : ∀ I ∈ L, m ≤ I.length) (hs : 1 < mass (dyadic k) L) :
    2^m < L.length^k := by
  have h := one_lt_pow₀ (hs.trans_le (uniform_bound hm)) hk.ne'
  rw [scaled_power hk, lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) m), one_mul] at h
  exact_mod_cast h

theorem endpoint {k m n : ℕ} {L : Leaves} (hk : 0 < k)
    (hbound : (2*n)^k ≤ 2^m) (hlen : L.length ≤ 2*n)
    (hall : ∀ I ∈ L, I.length = m) (T : Tree (dyadic k) [] L true) : False := by
  have h := strict_count (m := m) hk (fun I hI => (hall I hI).ge) (strict T)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hlen k).trans hbound)) h

end F6.Transfer
