import FifthNorm25Target
open Module
noncomputable section
namespace F25

private theorem exponent25 {I : Type} [Fintype I] (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (e : I → ℕ) (i : I) : Nat.factorization (∏ j, p j ^ e j) (p i) = e i := by
  classical
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [Finset.sum_eq_single i]
  · simp [Nat.factorization_pow, (hp i).factorization_self]
  · intro j _ ne
    have not_same : p j ≠ p i := fun h => ne (inj h)
    simp [Nat.factorization_pow, (hp j).factorization, not_same]
  · simp

/-- Clearing the rational denominator makes the valuation calculation
an identity in the unique factorization of positive integers. -/
private theorem rational25 (m n d : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (cop : Nat.Coprime 5 d) (r : ℚ)
    (hr : r ^ 5 * (n : ℚ) ^ d = (m : ℚ) ^ d) (p : ℕ) :
    Nat.ModEq 5 (m.factorization p) (n.factorization p) := by
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hq := hr
  rw [← r.num_div_den, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero _ hden),mul_comm ((m : ℚ) ^ d)] at hq
  have hi : r.num ^ 5 * (n : ℤ) ^ d = (r.den : ℤ) ^ 5 * (m : ℤ) ^ d := by
    exact_mod_cast hq
  have h := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  have num : r.num.natAbs ≠ 0 := by
    intro z
    have ne := mul_ne_zero (pow_ne_zero 5 r.den_ne_zero) (pow_ne_zero d hm)
    exact ne (h.symm.trans (by rw [z]; simp))
  have eq := congrArg (fun a : ℕ => Nat.factorization a p) h
  simp only [Nat.factorization_mul (pow_ne_zero 5 num) (pow_ne_zero d hn),
    Nat.factorization_mul (pow_ne_zero 5 r.den_ne_zero) (pow_ne_zero d hm),
    Nat.factorization_pow, Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eq
  apply Nat.ModEq.cancel_left_of_coprime cop
  unfold Nat.ModEq
  omega

theorem fifthNormClaim : FifthNormClaim := by
  intro K _ _ _ cop I _ p hp inj e f a eq i
  let w (s : I → ℕ) := ∏ j, p j ^ s j
  have nz (s) : w s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hp j).ne_zero)
  have lift (s : I → ℕ) : algebraMap ℚ K (w s : ℚ) = ∏ j, (p j : K) ^ s j := by
    simp [w]
  rw [← lift,← lift] at eq
  have h := congrArg (Algebra.norm ℚ) eq
  rw [map_mul,map_pow,Algebra.norm_algebraMap,Algebra.norm_algebraMap] at h
  rw [← exponent25 p hp inj e i,← exponent25 p hp inj f i]
  exact rational25 (w e) (w f) _ (nz e) (nz f) cop (Algebra.norm ℚ a) h (p i)

end F25
