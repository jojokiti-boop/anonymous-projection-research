import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Geometric lower bounds under a split with unequal child sizes.
The coefficient hypotheses are local. No analytic or tree hypothesis is used. -/
noncomputable section
namespace F6.Lift
open Finset

def g (w : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, w^j

theorem g_zero (w : ℝ) : g w 0 = 0 := by simp [g]
theorem g_one (w : ℝ) : g w 1 = 1 := by simp [g]

theorem g_append (w : ℝ) (a b : ℕ) :
    g w (a+b) = g w a + w^a * g w b := by
  unfold g
  rw [sum_range_add, mul_sum]
  simp only [pow_add]

theorem g_nonneg {w : ℝ} (hw : 0 ≤ w) (a : ℕ) : 0 ≤ g w a :=
  sum_nonneg (fun j _ => pow_nonneg hw j)

theorem g_subadd {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (a b : ℕ) :
    g w (a+b) ≤ g w a + g w b := by
  rw [g_append]
  exact add_le_add_left
    (mul_le_of_le_one_left (g_nonneg hw b) (pow_le_one₀ hw hw1)) _

theorem g_sum {ι : Type} {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (s : Finset ι) (a : ι → ℕ) :
    g w (∑ i ∈ s, a i) ≤ ∑ i ∈ s, g w (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (g_subadd hw hw1 _ _).trans (add_le_add (le_refl _) ih)

/-- Separate the first unit of every child. The minimum coefficient
pays for the tails and preserves any excess in the local sum. -/
theorem split_with_excess {ι : Type} [Fintype ι] {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hr : 0 < Fintype.card ι) {n : ι → ℕ} {h : ι → ℝ}
    (hn : ∀ i, 0 < n i) (hh : ∀ i, w^(Fintype.card ι - 1) ≤ h i) :
    g w (∑ i, n i) + ((∑ i, h i) - g w (Fintype.card ι)) ≤
      ∑ i, h i * g w (n i) := by
  let r := Fintype.card ι
  have hsize : (∑ i, n i) = r + ∑ i, (n i - 1) := by
    calc
      _ = ∑ i, (1 + (n i - 1)) :=
        sum_congr rfl (fun i _ => by have := hn i; omega)
      _ = _ := by simp [sum_add_distrib, r]
  have tail (i : ι) : w^r * g w (n i - 1) + h i ≤ h i * g w (n i) := by
    have hn' : n i = 1 + (n i - 1) := by have := hn i; omega
    have hpow : w^r ≤ h i * w := by
      calc
        w^r = w^(r-1) * w := by rw [← pow_succ, Nat.sub_add_cancel hr]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hh i) hw
    have heq : g w (n i) = 1 + w * g w (n i - 1) := by
      calc
        _ = g w (1 + (n i - 1)) := congrArg (g w) hn'
        _ = _ := by rw [g_append, g_one, pow_one]
    rw [heq, mul_add, mul_one, ← mul_assoc, add_comm _ (h i)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hpow (g_nonneg hw _)) _
  rw [hsize, g_append]
  calc
    _ = w^r * g w (∑ i, (n i - 1)) + ∑ i, h i := by unfold r; ring
    _ ≤ w^r * (∑ i, g w (n i - 1)) + ∑ i, h i :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (g_sum hw hw1 univ (fun i => n i - 1)) (pow_nonneg hw _)) _
    _ ≤ _ := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => tail i)

/-- The split inequality at arbitrary positive integer child sizes. -/
theorem numeric_split {r : ℕ} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hr : 0 < r)
    {n : Fin r → ℕ} {h : Fin r → ℝ} (hn : ∀ i, 0 < n i)
    (hh : ∀ i, w^(r-1) ≤ h i) (hs : g w r ≤ ∑ i, h i) :
    g w (∑ i, n i) ≤ ∑ i, h i * g w (n i) := by
  have he := split_with_excess (ι:=Fin r) hw.le hw1 (by simpa using hr) hn
    (h:=h) (by simpa using hh)
  rw [Fintype.card_fin] at he
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hs)).trans he

end F6.Lift
