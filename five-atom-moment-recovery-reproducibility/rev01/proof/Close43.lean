import Finish24Target
import Gram24
import Ternary24
import Radical24
import End43
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

set_option maxHeartbeats 900000 in
theorem close43Claim : Close43Claim := by
  intro k hk H J hi C _ b hb null A B twin da sa
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have db : finrank ℝ (range B) = 4 := twin.2.2.2.2.2.1.symm.trans da
  have sb := (match24 H J C A B twin b hb).symm.trans sa
  obtain ⟨P,q,ps,qs,eq,wp,lp⟩ :=
    radicalClaim (range A) b da hb.2.1 ((restrictedRank24 b A).trans sa)
  obtain ⟨Q,t,us,ts,et,wq,lq⟩ :=
    radicalClaim (range B) b db hb.2.1 ((restrictedRank24 b B).trans sb)
  have d : finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  obtain ⟨_,lo,hi4⟩ := ternaryClaim hk d d H J hi twin.2.1 twin.2.2.1
    (P.comp A.rangeRestrict) (Q.comp B.rangeRestrict)
    (ps.comp (ontoRange24 A)) (us.comp (ontoRange24 B)) q t qs ts
    (by intro i; simp only [Function.comp_apply,comp_apply,eq]; exact null i _ _ (ia.1 i) (ia.1 i))
    (by intro i; simp only [Function.comp_apply,comp_apply,et]; exact null i _ _ (ib.1 i) (ib.1 i))
    (by intro i j; simp only [Function.comp_apply,comp_apply,eq,et]
        exact gramClaim H J C A B twin b hb i j)
  obtain ⟨_,_,form⟩ := twin.2.2.2.2.2.2.2.2 b null
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := form (by rw [da]; simp [Slots23])
  exact end43Claim hk H J hi C b hb null A B twin da ev P Q ps us wp lp wq lq lo hi4

end F24
