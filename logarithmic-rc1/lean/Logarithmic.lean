import Threshold
import Mathlib.Data.Nat.Log

namespace Erasure

/-- An explicit logarithmic count in terms of base-two integer logarithms. -/
theorem logarithmic (d n : ℕ) (hn : 0 < n) :
    ∃ t : Fin ((4*d+1) * (2*((2*n).log2+1))) → ℕ, Function.Injective t ∧ (∀ i, 0 < t i) ∧
      ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card = n → Y.card = n →
      (∀ a, X.map (fun x => ∑ i, (t a:ℝ)^i.val * x i) =
            Y.map (fun x => ∑ i, (t a:ℝ)^i.val * x i)) → X = Y := by
  apply literal _ d hn
  rw [Nat.mul_div_cancel_left _ (by omega),pow_mul]
  exact lt_of_lt_of_le (show ((2*n:ℕ):ℝ) < 2^((2*n).log2+1) by exact_mod_cast Nat.lt_log2_self)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

end Erasure

#print axioms Erasure.logarithmic
