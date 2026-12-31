import Ternary24Target
import Match23
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

variable {k : ℕ}

private theorem gramPoly24 {E : Type} [Fintype E]
    (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ))
    (hb : ∀ j l : E, ∃ r : ℚ, b (Pi.single j 1) (Pi.single l 1) = (r : ℝ)) (i j : Fin (2*k)) :
    ∃ p : MvPolynomial ((Fin (2*k) × Fin k) ⊕ (Fin k × E)) ℚ,
    ∀ (H : Arr23 k) (A : RMap (Fin k) E),
    b (A (H i)) (A (H j)) = val22 (joint22 (Function.uncurry H) (entries23 A)) p := by
  let W := (Fin (2*k) × Fin k) ⊕ (Fin k × E)
  let f (l : Fin (2*k)) (e : E) : MvPolynomial W ℚ :=
    ∑ v : Fin k, MvPolynomial.X (Sum.inl (l,v)) * MvPolynomial.X (Sum.inr (v,e))
  choose r hr using hb
  refine ⟨∑ u, ∑ v, f i u * (f j v * MvPolynomial.C (r u v)),?_⟩
  intro H A
  let z := joint22 (Function.uncurry H) (entries23 A)
  have eq (l e) : val22 z (f l e) = A (H l) e := by
    conv_rhs => rw [← sum23 (H l),map_sum,Finset.sum_apply]
    simp only [f,val22,map_sum,map_mul,MvPolynomial.eval₂Hom_X',map_smul,Pi.smul_apply,
      smul_eq_mul]
    rfl
  change _ = val22 z _
  rw [map_sum]
  conv_lhs => rw [← sum23 (A (H i)),map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_sum,map_smul,smul_apply,smul_eq_mul]
  conv_lhs => rw [← sum23 (A (H j)),map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,smul_eq_mul,hr,map_mul,map_mul,eq,eq]
  congr 2
  rw [val22, MvPolynomial.eval₂Hom_C]
  rfl

theorem gramClaim : GramClaim := by
  intro k H J C A B twin b hb i j
  let original : DecidableEq Slots23 := inferInstance
  letI other : DecidableEq Slots23 := fun x y => Classical.propDecidable (x=y)
  have ratB : ∀ i j : Slots23, ∃ r : ℚ, b (Pi.single i 1) (Pi.single j 1) = (r : ℝ) := by
    rw [show other = original from Subsingleton.elim _ _]
    exact hb.2.2
  obtain ⟨p,e⟩ := gramPoly24 b ratB i j
  rw [e H A,e J B]
  exact twin.2.2.2.2.2.2.2.1 p

theorem match24 (H J : Arr23 k) (C : Fin (2*k) → RMap Slots23 Labels)
    (A B : RMap (Fin k) Slots23) (twin : twin23 C H J A B) (b : Pair23) (hb : splitRat23 b) :
    finrank ℝ (range (pull23 b A)) = finrank ℝ (range (pull23 b B)) := by
  let original : DecidableEq Slots23 := inferInstance
  letI other : DecidableEq Slots23 := fun x y => Classical.propDecidable (x=y)
  have ratB : ∀ i j : Slots23, ∃ r : ℚ, b (Pi.single i 1) (Pi.single j 1) = (r : ℝ) := by
    rw [show other = original from Subsingleton.elim _ _]
    exact hb.2.2
  exact matchClaim C H J A B twin b ratB

theorem ontoRange24 {V E : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
    (A : V →ₗ[ℝ] E) : Function.Surjective A.rangeRestrict := by
  rintro ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

theorem restrictedRank24 (b : Pair23) (A : RMap (Fin k) Slots23) :
    finrank ℝ (range (restrict24 b (range A))) = finrank ℝ (range (pull23 b A)) := by
  let P := A.rangeRestrict
  have sur := ontoRange24 A
  have inj := dualMap_injective_iff.mpr sur
  have eq : pull23 b A = (dualMap P).comp ((restrict24 b (range A)).comp P) := rfl
  rw [eq,range_comp,range_comp,range_eq_top.mpr sur,Submodule.map_top]
  have e := finrank_range_of_inj (show Function.Injective ((dualMap P).comp
    (range (restrict24 b (range A))).subtype) from inj.comp (range (restrict24 b (range A))).subtype_injective)
  change finrank ℝ (range ((dualMap P).comp (range (restrict24 b (range A))).subtype)) = _ at e
  rw [range_comp,Submodule.range_subtype] at e
  exact e.symm

end F24
