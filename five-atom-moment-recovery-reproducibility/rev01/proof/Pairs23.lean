import Pairs23Target

-- Coordinate helpers adapted from Generic23 and polynomial substitution
-- from Propagate22. The input G and the given solution are retained.
open Module LinearMap F18 F19 F22
open scoped Classical
noncomputable section
namespace F23
section
variable {V E : Type} [Fintype V]
private def decode23 : (V × E → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x := {
    toFun := fun v => ∑ i, v i • (fun e => x (i,e))
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  map_add' := by
    intros; apply LinearMap.ext; intro v; funext l
    simp [Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros; apply LinearMap.ext; intro v; funext l
    simp [Finset.sum_apply,Finset.mul_sum,mul_left_comm]
private theorem decodeEntry23 (x : V × E → ℝ) (v : V) (e : E) :
    decode23 x (Pi.single v 1) e = x (v,e) := by
  simp [decode23,Finset.sum_apply,Pi.single_apply,ite_apply]
private theorem elementary23 [DecidableEq (V × E)] (v : V) (e : E) (h : V → ℝ) :
    decode23 (Pi.single (v,e) 1) h = h v • (Pi.single e 1 : E → ℝ) := by
  funext j
  simp [decode23,Finset.sum_apply,Pi.single_apply,Prod.mk.injEq,ite_and,mul_ite]
private theorem onto23 :
    Function.Surjective (decode23 (V := V) (E := E)) := by
  intro A
  refine ⟨fun p => A (Pi.single p.1 1) p.2,?_⟩
  apply LinearMap.ext
  intro v
  have ex : (∑ i, v i • (Pi.single i 1 : V → ℝ)) = v := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply,mul_ite]
  conv_rhs => rw [← ex]
  rw [map_sum]
  simp only [map_smul]
  rfl
end

section
variable {D I : Type} [Fintype I]
/- Substitute the polynomial generators of the given chart into an arbitrary
rational polynomial in the base and the unknown. -/
private theorem substitute23 (G : (D → ℝ) → I → I → ℝ) (hg : chart22 G)
    (p : MvPolynomial (D ⊕ I) ℚ) :
    ∃ q : MvPolynomial (D ⊕ I) ℚ, ∀ b c,
      val22 (joint22 b (eval22 G b c)) p = val22 (joint22 b c) q := by
  have coords (s : D ⊕ I) : ∃ q : MvPolynomial (D ⊕ I) ℚ, ∀ b c,
      joint22 b (eval22 G b c) s = val22 (joint22 b c) q := by
    cases s with
    | inl d =>
      exact ⟨MvPolynomial.X (Sum.inl d),fun b c => (MvPolynomial.eval₂Hom_X'
        (Rat.castHom ℝ) (joint22 b c) (Sum.inl d)).symm⟩
    | inr j =>
      have hg' (i) : ∃ p, ∀ h, G h i j = val22 h p := hg i j
      choose p hp using hg'
      refine ⟨∑ i, MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (p i),?_⟩
      intro b c
      change eval22 G b c j = _
      simp only [eval22,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp,val22,
        map_sum,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename]
      rfl
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r,fun b c => by simp [val22]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun b c => by rw [map_add,hu,hv,map_add]⟩
  | mul_X p s hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := coords s
    refine ⟨u*v,fun b c => ?_⟩
    rw [map_mul,hu,map_mul,←hv]
    unfold val22
    rw [MvPolynomial.eval₂Hom_X']

end

theorem pairsClaim : PairsClaim := by
  intro I V E W _ _ _ _ C c H G hg gen t hi A ha _ p hp S top Y hy
  letI : DecidableEq (V × E) := Classical.typeDecidableEq _
  let R := LinearEquiv.curry ℝ ℝ I W
  let L (a : I × V → ℝ) := R.symm.toLinearMap.comp ((incidence C (Function.curry a)).comp decode23)
  have eq (J : I → V → ℝ) : finrank ℝ (range (L (Function.uncurry J))) =
      finrank ℝ (range (incidence C J)) := by
    unfold L
    rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr onto23),
      LinearEquiv.finrank_map_eq]
    rfl
  have mp : matPoly22 L := by
    rintro ⟨v,e⟩ ⟨i,w⟩
    obtain ⟨q,hq⟩ := c i e w
    refine ⟨MvPolynomial.X (i,v) * MvPolynomial.C q,?_⟩
    intro a
    change C i (decode23 (Pi.single (v,e) 1) (Function.curry a i)) w = _
    rw [elementary23,map_smul,Pi.smul_apply,hq]
    simp [val22,Function.curry]
  have mz : top22 L (Function.uncurry S) := by
    intro a
    have h := top (Function.curry a)
    rw [← eq, ← eq] at h
    exact h
  obtain ⟨z,rfl⟩ := onto23 Y
  have hz : z ∈ ker (L (Function.uncurry S)) := by
    have h : incidence C S (decode23 z) = 0 := funext hy
    change R.symm (incidence C S (decode23 z)) = 0
    rw [h,map_zero]
  have ent : entries23 (decode23 z) = z := funext fun j => decodeEntry23 z j.1 j.2
  rw [ent]
  refine propagateClaim L mp (Function.uncurry H) t hi p ?_ _ mz z hz
  intro x hx
  have ic : incidence C H (decode23 x) = 0 := by
    apply R.symm.injective
    rw [map_zero]
    exact hx
  obtain ⟨v,hv⟩ := gen (decode23 x) (fun i => congrFun ic i)
  have ex : x = eval22 G (Function.uncurry H) v :=
    funext fun j => (decodeEntry23 x j.1 j.2).symm.trans (hv j.1 j.2)
  have ea : entries23 A = eval22 G (Function.uncurry H) t :=
    funext fun j => ha j.1 j.2
  obtain ⟨q,hq⟩ := substitute23 G hg p
  rw [ea,hq] at hp
  have eq0 : q = 0 := hi (hp.trans (map_zero _).symm)
  rw [ex,hq,eq0,map_zero]

end F23
