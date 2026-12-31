import Transfer
import Doubling

noncomputable section
namespace Eight24
open EightD24

def evalRow (a b : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun x := a * x.1 + b * x.2
  map_add' x y := by simp [mul_add]; abel
  map_smul' r x := by simp [mul_add, mul_left_comm]

/-- Explicit list in Theorem 1. The exponent is a natural number. -/
def fixed : Forms := fun i =>
  if i.val = 0 then evalRow 1 0
  else if i.val = 1 then evalRow 0 1
  else if i.val = 2 then evalRow 1 1
  else evalRow 1 ((2 : ℝ) ^ (41 * 24 ^ (i.val - 3) : ℕ))

/-- This equivalence leaves the rank assertion open in Lean. -/
theorem fixed_iff : RankTest fixed 24 ↔ Eight24.SeparatesThrough fixed 24 :=
  rank24_iff_through24 fixed

theorem sufficient_of_rank (D : Forms) (h : RankTest D 24) {n : ℕ} (hn : n ≤ 24) :
    Sufficient 8 n := upper ⟨D, through24_of_rank D h⟩ hn

theorem interval_of_rank (D : Forms) (h : RankTest D 24) (hf : F8)
    {n : ℕ} (lo : 15 ≤ n) (hi : n ≤ 24) : LeastRows 8 n :=
  exact_interval hf ⟨D, through24_of_rank D h⟩ lo hi

#print axioms fixed_iff
#print axioms sufficient_of_rank
#print axioms interval_of_rank
end Eight24

