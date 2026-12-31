import Transfer25Target
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

variable {k : ℕ} {E W I D : Type}

private theorem expand [Fintype E] (C : I → RMap E W) (c : cuts22 C) (i : I) (w : W)
    (x : (D → ℝ) → E → ℝ) (pol : ∀ e, ∃ p, ∀ t, x t e = val22 t p) :
    ∃ p, ∀ t, C i (x t) w = val22 t p := by
  choose a ha using pol
  choose b hb using fun e => c i e w
  refine ⟨∑ e, a e * MvPolynomial.C (b e),fun t => ?_⟩
  conv_lhs => rw [← sum23 (x t),map_sum,Finset.sum_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,ha,hb,map_mul]
  congr 1
  rw [val22,MvPolynomial.eval₂Hom_C]
  rfl

private def stack25 (P Q : RMap E W) : RMap E (Bool × W) where
  toFun x j := (if j.1 then P else Q) x j.2
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

private theorem countStack {V : Type} [Fintype V] [Fintype E] [Fintype W] (P Q : RMap E W) (A : RMap V E) :
    finrank ℝ (Submodule.span ℝ (Set.range (fun i => stack25 P Q (A (Pi.single i 1))))) +
      finrank ℝ (slice25 (range A) P ⊓ slice25 (range A) Q : Submodule ℝ (range A)) =
    finrank ℝ (range A) := by
  let S := range A
  let f := (stack25 P Q).comp S.subtype
  have kerf : ker f = slice25 S P ⊓ slice25 S Q := by
    ext x
    change f x = 0 ↔ P x.val = 0 ∧ Q x.val = 0
    refine ⟨fun h => ⟨funext fun w => congrFun h (true,w),funext fun w => congrFun h (false,w)⟩,?_⟩
    rintro ⟨p,q⟩
    funext ⟨j,w⟩
    cases j
    · exact congrFun q w
    · exact congrFun p w
  have target := f.finrank_range_add_finrank_ker
  rw [kerf] at target
  let e := Pi.basisFun ℝ V
  have eq : (fun i => stack25 P Q (A (Pi.single i 1))) =
      ((stack25 P Q).comp A) ∘ e := by
    funext i
    rw [← Pi.basisFun_apply]
    rfl
  rw [eq,Set.range_comp,← Submodule.map_span,e.span_eq,Submodule.map_top,range_comp]
  unfold f at target
  rw [range_comp,Submodule.range_subtype] at target
  exact target

private theorem propTransfer {V : Type} (a b : D → ℝ)
    (hi : ∀ p, val22 a p = 0 ↔ val22 b p = 0)
    (v w : (D → ℝ) → V → ℝ)
    (pv : ∀ i, ∃ p, ∀ t, v t i = val22 t p) (pw : ∀ j, ∃ p, ∀ t, w t j = val22 t p) :
    (∃ c : ℝ, v a = c • w a) → ∃ c : ℝ, v b = c • w b := by
  rintro ⟨c,eq⟩
  by_cases hz : w a = 0
  · refine ⟨0,?_⟩
    rw [zero_smul]
    funext i
    obtain ⟨p,hp⟩ := pv i
    rw [hp]
    apply (hi p).mp
    rw [← hp,eq,hz,smul_zero]
    rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  obtain ⟨r,hr⟩ := pw j
  obtain ⟨s,hs⟩ := pv j
  have nz : w b j ≠ 0 := by rw [hr]; exact fun h => hj (by rw [hr]; exact (hi _).mpr h)
  refine ⟨v b j / w b j,?_⟩
  funext i
  obtain ⟨p,hp⟩ := pv i
  obtain ⟨q,hq⟩ := pw i
  have hh := hi (p*r-s*q)
  simp only [map_sub,map_mul,← hp,← hr,← hs,← hq] at hh
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff nz]
  apply sub_eq_zero.mp
  apply hh.mp
  rw [eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

set_option maxHeartbeats 900000 in
theorem transportClaim : TransportClaim := by
  intro k E W _ _ H J C c A B twin L M x y
  let D := (Fin (2*k) × Fin k) ⊕ (Fin k × E)
  let a := joint22 (Function.uncurry H) (entries23 A)
  let b := joint22 (Function.uncurry J) (entries23 B)
  have hi : ∀ p, val22 a p = 0 ↔ val22 b p = 0 := twin.2.2.2.2.2.2.2.1
  let obs (t : D → ℝ) (i : Fin (2*k)) (e : E) := ∑ j : Fin k, t (.inl (i,j)) * t (.inr (j,e))
  have obsEq (F : Arr23 k) (P : RMap (Fin k) E) (i) :
      P (F i) = obs (joint22 (Function.uncurry F) (entries23 P)) i := by
    conv_lhs => rw [← sum23 (F i),map_sum]
    funext e
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    rfl
  let g (u i : Fin (2*k)) (t : D → ℝ) := C u (obs t i)
  have pg u i w : ∃ p, ∀ t, g u i t w = val22 t p := by
    apply expand C c u w (fun t => obs t i)
    intro e
    refine ⟨∑ j : Fin k, MvPolynomial.X (.inl (i,j)) * MvPolynomial.X (.inr (j,e)),fun t => ?_⟩
    simp only [obs,val22,map_sum,map_mul,MvPolynomial.eval₂Hom_X']
  refine ⟨?_,?_,?_⟩
  · intro i j
    let f (t : D → ℝ) (l : Fin k) := stack25 (C i) (C j) (fun e => t (.inr (l,e)))
    have rank := transferRank23 a b hi f (by
      rintro l ⟨u,w⟩
      suffices hh : ∀ m, ∃ p, ∀ t : D → ℝ, C m (fun e => t (.inr (l,e))) w = val22 t p by
        cases u
        · exact hh j
        · exact hh i
      intro m
      apply expand C c m w (fun t : D → ℝ => fun e => t (.inr (l,e)))
      intro e
      exact ⟨MvPolynomial.X (.inr (l,e)),fun t => (MvPolynomial.eval₂Hom_X' ..).symm⟩)
    have ra : finrank ℝ (Submodule.span ℝ (Set.range (f a))) +
        finrank ℝ (L i ⊓ L j : Submodule ℝ (range A)) = finrank ℝ (range A) :=
      countStack (C i) (C j) A
    rw [rank,twin.2.2.2.2.2.1] at ra
    exact Nat.add_left_cancel (ra.trans (countStack (C i) (C j) B).symm)
  · intro u i
    change C u (A (H i)) = 0 ↔ C u (B (J i)) = 0
    rw [obsEq,obsEq,funext_iff,funext_iff]
    apply forall_congr'
    intro w
    obtain ⟨p,hp⟩ := pg u i w
    change g u i a w = 0 ↔ g u i b w = 0
    rw [hp,hp]; exact hi p
  · intro u i j
    change (∃ r : ℝ, C u (A (H i) - r • A (H j)) = 0) ↔
      (∃ r : ℝ, C u (B (J i) - r • B (J j)) = 0)
    simp only [map_sub,map_smul,sub_eq_zero,obsEq]
    exact ⟨propTransfer a b hi (g u i) (g u j) (pg u i) (pg u j),
      propTransfer b a (fun p => (hi p).symm) (g u i) (g u j) (pg u i) (pg u j)⟩
end F25
