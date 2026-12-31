import Gram24
import Ternary24
import End24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

theorem perfect24 (S : Submodule ℝ Space23) (b : Pair23) (dim : finrank ℝ S = 3)
    (rank : finrank ℝ (range (restrict24 b S)) = 3) :
    ∃ q : S ≃ₗ[ℝ] Dual ℝ S, (∀ x y : S, q x y = b x.val y.val) ∧
    (∀ x ∈ S, (∀ y ∈ S, b x y = 0) → x = 0) := by
  let P := restrict24 b S
  have e := P.finrank_range_add_finrank_ker
  change finrank ℝ (range P) = 3 at rank
  have hker : ker P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have inj := ker_eq_bot.mp hker
  have sur : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  refine ⟨LinearEquiv.ofBijective P ⟨inj,sur⟩,fun _ _ => rfl,?_⟩
  intro x hx h
  have z : (⟨x,hx⟩ : S) = 0 := inj (by
    rw [map_zero]
    apply LinearMap.ext
    intro y
    exact h _ y.property)
  exact congrArg Subtype.val z

theorem close33Claim : Close33Claim := by
  intro k hk H J hi C _ b hb null A B twin da sa
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have db : finrank ℝ (range B) = 3 := twin.2.2.2.2.2.1.symm.trans da
  have sb := (match24 H J C A B twin b hb).symm.trans sa
  obtain ⟨q,eq,nda⟩ := perfect24 (range A) b da ((restrictedRank24 b A).trans sa)
  obtain ⟨t,et,ndb⟩ := perfect24 (range B) b db ((restrictedRank24 b B).trans sb)
  obtain ⟨frame,lo,hi4⟩ := ternaryClaim hk da db H J hi twin.2.1 twin.2.2.1
    A.rangeRestrict B.rangeRestrict (ontoRange24 A) (ontoRange24 B) q t
    (by intro x y; rw [eq,eq,hb.2.1]) (by intro x y; rw [et,et,hb.2.1])
    (by intro i; rw [eq]; exact null i _ _ (ia.1 i) (ia.1 i))
    (by intro i; rw [et]; exact null i _ _ (ib.1 i) (ib.1 i))
    (by intro i j; rw [eq,et]; exact gramClaim H J C A B twin b hb i j)
  exact endClaim hk H J C b hb null A B twin da nda ndb frame lo hi4

end F24
