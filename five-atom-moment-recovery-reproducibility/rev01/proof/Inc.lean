import IncTarget
import Skew
open LinearMap Module F18
namespace F19

def family {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] (C : I → E →ₗ[K] W) :
    (I → V) →ₗ[K] (V →ₗ[K] E) →ₗ[K] (I → W) where
  toFun := incidence C
  map_add' := by intro a b; ext B i; simp [incidence]
  map_smul' := by intro c a; ext B i; simp [incidence]

set_option maxHeartbeats 260000 in
theorem incClaim : IncClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw sat
  let p : (I → W) →ₗ[K] K :=
    { toFun z := ∑ i, w i (z i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  obtain ⟨O,first,rule,diag,_,ev⟩ :=
    @skewClaim K (I → V) (V →ₗ[K] E) (I → W) _ _ _ _ _ _ _ _ _ _ _ (family (V := V) C) H hm A p (funext ha) hw
  refine ⟨O,diag,?_,ev⟩
  apply le_antisymm
  · intro F hF
    obtain ⟨B,hB⟩ := first F
    have inside (v : V) : B v ∈ range A := by
      apply sat
      intro i
      have hz := (rule F B hB (fun j => if j=i then v else 0)).symm
      rw [mem_ker.mp hF,zero_apply] at hz
      simpa [p,family,incidence,apply_ite] using hz
    obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    let X := s.comp (B.codRestrict (range A) inside)
    have x (v) : A (X v) = B v :=
      congrArg Subtype.val (LinearMap.ext_iff.mp hs ⟨B v,inside v⟩)
    have z (i) : F i - X (H i) ∈ slice C A i := by
      change C i (A (F i - X (H i))) = 0
      rw [map_sub,x,map_sub,sub_eq_zero]
      exact (congrFun hB i).symm
    refine ⟨(X,fun i => ⟨_,z i⟩),?_⟩
    funext i
    exact add_sub_cancel _ _
  · rintro _ ⟨⟨X,l⟩,rfl⟩
    apply mem_ker.mpr
    apply LinearMap.ext
    intro R
    have h : family C H (A.comp X) = family C (trivialChanges C A H (X,l)) A := by
      funext i
      change C i (A (X (H i))) = C i (A (X (H i) + (l i).val))
      rw [map_add,map_add,show C i (A (l i).val)=0 from (l i).property,add_zero]
    rw [rule _ _ h]
    change (∑ i, w i (C i (A (X (R i))))) = 0
    exact Finset.sum_eq_zero fun i _ =>
      @F18.cokernelClaim K V E W I _ _ _ _ _ _ _ _ _ _ C H hm A (fun i => (w i).comp (C i)) ha
        (fun j z hz => by simp [hz]) hw i (X (R i))
end F19
