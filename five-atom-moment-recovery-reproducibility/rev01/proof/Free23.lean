import Free23Target
import Fields23

namespace F23

theorem algebraic23 {D : Type} (x : D → ℝ) (hx : Function.Injective (F22.val22 x)) :
    AlgebraicIndependent ℚ x := hx

theorem fixedPolynomial23 {D : Type} (x : D → ℝ) (d : Derivation ℚ ℝ ℝ)
    (h : ∀ j, d (x j) = 0) (p : MvPolynomial D ℚ) : d (F22.val22 x p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [F22.val22, MvPolynomial.eval₂Hom_C]
    exact d.map_algebraMap c
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, d.leibniz, hp, smul_zero, add_zero]
    rw [F22.val22, MvPolynomial.eval₂Hom_X', h, smul_zero]

theorem freeClaim : FreeClaim := by
  intro D I _ G hG a t h u
  obtain ⟨d, hd⟩ := prescribeClaim _ (algebraic23 _ h) (Sum.elim (fun _ => 0) u)
  have ha (j : D) : d (a j) = 0 := hd (Sum.inl j)
  have ht (i : I) : d (t i) = u i := hd (Sum.inr i)
  refine ⟨d, ha, fun j => ?_⟩
  have h0 (i : I) : d (G a i j) = 0 := by
    obtain ⟨p, hp⟩ := hG i j
    exact (congrArg d (hp a)).trans (fixedPolynomial23 a d ha p)
  simp only [F22.eval22, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.leibniz, h0, ht, smul_zero, zero_add, smul_eq_mul, mul_comm]

end F23
