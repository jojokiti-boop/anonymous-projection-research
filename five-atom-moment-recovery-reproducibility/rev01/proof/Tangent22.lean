import Tangent22Target

noncomputable section
open Module LinearMap F18 F19
namespace F22

private theorem tanAnn {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (Ω : X →ₗ[K] X →ₗ[K] K) (alt : ∀ x, Ω x x = 0) :
    range Ω = (ker Ω).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    have z := alt (x+y)
    rwa [map_add Ω, add_apply, mem_ker.mp hy, zero_apply, add_zero,
      map_add, alt x, zero_add] at z
  have f := Ω.finrank_range_add_finrank_ker
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker Ω)
  exact Nat.add_right_cancel (f.trans ((Nat.add_comm _ _).trans a).symm)

set_option maxHeartbeats 900000 in
theorem tangentClaim : TangentClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ C H A w ann common Ω alt rad
  let S := range A
  have dom (i) : S ≤ ker ((w i).comp (C i)) := fun z hz => (common z).mp hz i
  let q (i) := S.liftQ ((w i).comp (C i)) (dom i)
  have ev (i) (v : E) : q i (S.mkQ v) = w i (C i v) := rfl
  have sep (z : E ⧸ S) (hz : ∀ i, q i z = 0) : z = 0 := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective z
    apply mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact (common v).mpr hz
  have zero (i) (z : E ⧸ S) (h : z ∈ (ker (C i)).map S.mkQ) : q i z = 0 := by
    obtain ⟨v,hv,rfl⟩ := h
    rw [ev, mem_ker.mp hv, map_zero]
  obtain ⟨s,hs⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  have back (v : E ⧸ S) : S.mkQ (s v) = v := LinearMap.ext_iff.mp hs v
  let Γ : tangent22 C S →ₗ[K] ((I → V) →ₗ[K] K) :=
    { toFun g :=
        { toFun F := ∑ i, q i (g.val (A.rangeRestrict (F i)))
          map_add' := by intro F R; simp [Finset.sum_add_distrib]
          map_smul' := by intro a F; simp [Finset.mul_sum] }
      map_add' := by intro g h; ext F; simp [Finset.sum_add_distrib]
      map_smul' := by intro a g; ext F; simp [Finset.mul_sum] }
  have inj : Function.Injective Γ := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro g hg
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,hv⟩ := (range_eq_top.mp A.range_rangeRestrict) x
    rw [← hv]
    apply sep
    intro i
    have e := LinearMap.ext_iff.mp hg (fun j => if j = i then v else 0)
    simpa [Γ, apply_ite] using e
  have sub : range Γ ≤ range Ω := by
    rw [tanAnn Ω alt]
    rintro _ ⟨g,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro F hF
    obtain ⟨Y,hy,e⟩ := (rad F).mp hF
    let Y' := Y.codRestrict S hy
    have eq (i) : q i (g.val (A.rangeRestrict (F i))) = q i (g.val (Y' (H i))) := by
      have z : C i (A.rangeRestrict (F i) - Y' (H i)).val = 0 := by
        change C i (A (F i) - Y (H i)) = 0
        rw [map_sub,e,sub_self]
      have h := zero i _ (g.property i _ z)
      rwa [map_sub, map_sub, sub_eq_zero] at h
    calc
      Γ g F = ∑ i, q i (g.val (Y' (H i))) :=
        Finset.sum_congr rfl (fun i _ => eq i)
      _ = ∑ i, w i (C i (s (g.val (Y' (H i))))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ev,back]
      _ = 0 := ann (s.comp (g.val.comp Y'))
  refine ⟨Γ,inj,sub,?_,?_,?_⟩
  · intro g
    exact ⟨s.comp (g.val.comp A.rangeRestrict), fun v => back _⟩
  · intro g Y h F
    apply Finset.sum_congr rfl
    intro i _
    rw [← h, ev]
  have r := Submodule.finrank_mono sub
  rwa [finrank_range_of_inj inj] at r

set_option maxHeartbeats 600000 in
theorem tangentMaxClaim : TangentMaxClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw sat
  let p : (I → W) →ₗ[K] K :=
    { toFun z := ∑ i, w i (z i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  obtain ⟨Ω,first,rule,diag,_,even⟩ :=
    @skewClaim K (I → V) (V →ₗ[K] E) (I → W) _ _ _ _ _ _ _ _ _ _ _
      (family (V := V) C) H hm A p (funext ha) hw
  have common (z : E) : z ∈ range A ↔ ∀ i, w i (C i z) = 0 := by
    refine ⟨?_, sat z⟩
    rintro ⟨v,rfl⟩ i
    exact @F18.cokernelClaim K V E W I _ _ _ _ _ _ _ _ _ _ C H hm A
      (fun j => (w j).comp (C j)) ha (fun j t ht => by simp [ht]) hw i v
  have rad : imageRad22 C H A Ω := by
    intro F
    constructor
    · intro hF
      obtain ⟨Y,hY⟩ := first F
      refine ⟨Y,?_,fun i => congrFun hY i⟩
      intro v
      apply sat
      intro i
      have hz := (rule F Y hY (fun j => if j=i then v else 0)).symm
      rw [mem_ker.mp hF,zero_apply] at hz
      simpa [p,family,incidence,apply_ite] using hz
    · rintro ⟨Y,hY,eq⟩
      apply mem_ker.mpr
      apply LinearMap.ext
      intro R
      rw [rule _ _ (show family C H Y = family C F A from funext eq)]
      exact Finset.sum_eq_zero (fun i _ => (common _).mp (hY (R i)) i)
  exact ⟨Ω,first,rule,diag,rad,even,tangentClaim C H A w hw common Ω diag rad⟩

end F22
