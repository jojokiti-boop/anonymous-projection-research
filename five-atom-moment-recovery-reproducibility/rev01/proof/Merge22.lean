import Merge22Target
import Track22
noncomputable section
open Module LinearMap F18 F19
namespace F22
variable {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]

omit [FiniteDimensional K V] [FiniteDimensional K E] [FiniteDimensional K W] [Fintype I] in
/-- Construct the quotient map without choosing independent coordinates
for the source restriction or for any of the intersections. -/
theorem mergeRep (C : I → E →ₗ[K] W) (A Y : V →ₗ[K] E)
    (base : ∀ v, A v = 0 → Y v ∈ range A)
    (per : ∀ i v, C i (A v) = 0 → C i (Y v) ∈ range ((C i).comp A)) :
    ∃ g, represents22 C A g Y := by
  let S := range A
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have proj (x : S) : A (s x) = x.val := congrArg Subtype.val (LinearMap.ext_iff.mp hs x)
  let f := S.mkQ.comp (Y.comp s)
  have h (i) (x : S) (hx : C i x.val = 0) : f x ∈ (ker (C i)).map S.mkQ := by
    obtain ⟨v,hv⟩ := per i (s x) (by rw [proj]; exact hx)
    refine ⟨Y (s x) - A v, mem_ker.mpr ?_,?_⟩
    · rw [map_sub,sub_eq_zero]
      exact hv.symm
    · have va : S.mkQ (A v) = 0 := mem_ker.mp
        (by rw [Submodule.ker_mkQ]; exact ⟨v,rfl⟩)
      rw [map_sub,va,sub_zero]
      rfl
  refine ⟨⟨f,h⟩,?_⟩
  intro v
  change S.mkQ (Y v) = S.mkQ (Y (s (A.rangeRestrict v)))
  rw [←sub_eq_zero,←map_sub,←map_sub]
  apply mem_ker.mp
  rw [Submodule.ker_mkQ]
  apply base
  rw [map_sub,proj]
  exact sub_self _

set_option maxHeartbeats 500000 in
omit [FiniteDimensional K W] [Fintype I] in
theorem mergeTrack [Infinite K]
    (C : I → E →ₗ[K] W) (H : I → V)
    (hm : ∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H)))
    (A : V →ₗ[K] E) (ha : ∀ i, C i (A (H i)) = 0) (prof : profile22 C A) :
    ∀ F, ∃ Y g, incidence C H Y = incidence C F A ∧ represents22 C A g Y := by
  obtain ⟨R,_,lift⟩ := trackClaim (family (V := V) C) H hm A (funext ha)
  intro F
  obtain ⟨hy,step⟩ := lift F
  let Y := R (incidence C F A)
  have b : ∀ v, A v = 0 → Y v ∈ range A := by
    apply step (LinearMap.id : (V →ₗ[K] E) →ₗ[K] (V →ₗ[K] E))
    intro L hl Z hz
    exact (prof L hl Z (fun i => congrFun hz i)).1
  have p (i) : ∀ v, C i (A v) = 0 → C i (Y v) ∈ range ((C i).comp A) := by
    apply step ((C i).compRight K : (V →ₗ[K] E) →ₗ[K] (V →ₗ[K] W))
    intro L hl Z hz
    exact (prof L hl Z (fun j => congrFun hz j)).2 i
  obtain ⟨g,hg⟩ := mergeRep C A Y b p
  exact ⟨Y,g,hy,hg⟩

private theorem mergeDescend {X D : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup D] [Module K D] (Ω : X →ₗ[K] X →ₗ[K] K)
    (alt : ∀ x, Ω x x = 0) (Γ : D →ₗ[K] X →ₗ[K] K) (inj : Function.Injective Γ)
    (eq : range Ω = range Γ) :
    ∃ (δ : X →ₗ[K] D) (β : D →ₗ[K] D →ₗ[K] K),
    (∀ g, β g g = 0) ∧ ker β = ⊥ ∧ Function.Surjective δ ∧ ker δ = ker Ω ∧
    (∀ F R, Ω F R = β (δ F) (δ R)) ∧ ∀ x, Γ (δ x) = Ω x := by
  let t := LinearEquiv.ofInjective Γ inj
  let w := Ω.codRestrict (range Γ) (fun x => eq ▸ (show Ω x ∈ range Ω from ⟨x,rfl⟩))
  let δ := t.symm.toLinearMap.comp w
  have de (x) : Γ (δ x) = Ω x := congrArg Subtype.val (t.apply_symm_apply (w x))
  have sur : Function.Surjective δ := by
    intro g
    have hm : Γ g ∈ range Ω := by rw [eq]; exact ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,inj ((de x).trans hx)⟩
  have ke : ker δ = ker Ω := by
    ext x
    rw [mem_ker,mem_ker,←de,←map_zero Γ,inj.eq_iff]
  obtain ⟨s,hs⟩ := δ.exists_rightInverse_of_surjective (range_eq_top.mpr sur)
  have se (g) : δ (s g) = g := LinearMap.ext_iff.mp hs g
  have left (x) : Ω (s (δ x)) = Ω x := by rw [←de,se,de]
  have skew (x y) : Ω x y = - Ω y x := by
    have h := alt (x+y)
    rwa [map_add Ω,add_apply,map_add,map_add,alt x,alt y,zero_add,add_zero,
      add_eq_zero_iff_eq_neg] at h
  let β := Ω.compl₁₂ s s
  have pull (x y) : Ω x y = β (δ x) (δ y) := by
    change Ω x y = Ω (s (δ x)) (s (δ y))
    rw [left,skew,skew x (s _),left]
  have bk : ker β = ⊥ := by
    apply ker_eq_bot'.mpr
    intro g hg
    obtain ⟨x,rfl⟩ := sur g
    apply mem_ker.mp
    rw [ke]
    apply mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [pull,hg,zero_apply,zero_apply]
  exact ⟨δ,β,fun g => alt (s g),bk,sur,ke,pull,de⟩

set_option maxHeartbeats 1200000 in
theorem mergeClaim : MergeClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw sat prof
  obtain ⟨Ω,first,rule,alt,rad,ev,Γ,inj,sub,_,eval,_⟩ := tangentMaxClaim C H hm A w ha hw sat
  have rep (F) (Y) (hy : incidence C H Y = incidence C F A) :
      ∃ g, represents22 C A g Y ∧ Γ g = Ω F := by
    obtain ⟨Z,g,hz,hg⟩ := mergeTrack C H hm A ha prof F
    have eq : Γ g = Ω F := LinearMap.ext fun R => (eval g Z hg R).trans (rule F Z hz R).symm
    have same (i) : C i ((Y-Z) (H i)) = 0 := by
      rw [sub_apply,map_sub,sub_eq_zero]
      exact congrFun (hy.trans hz.symm) i
    refine ⟨g,?_,eq⟩
    intro v
    rw [← hg v,← sub_eq_zero,← map_sub,← sub_apply]
    apply mem_ker.mp
    rw [Submodule.ker_mkQ]
    apply sat
    intro i
    exact @F18.cokernelClaim K V E W I _ _ _ _ _ _ _ _ _ _ C H hm (Y-Z)
      (fun j => (w j).comp (C j)) same (fun j t ht => by simp [ht]) hw i v
  have eq : range Ω = range Γ := by
    apply le_antisymm _ sub
    rintro _ ⟨F,rfl⟩
    obtain ⟨Y,hy⟩ := first F
    obtain ⟨g,_,hg⟩ := rep F Y hy
    exact ⟨g,hg⟩
  obtain ⟨δ,β,altβ,nondeg,sur,ke,pull,de⟩ := mergeDescend Ω alt Γ inj eq
  have dim : finrank K (tangent22 C (range A)) = finrank K (range Ω) := by
    rw [eq,finrank_range_of_inj inj]
  refine ⟨Ω,δ,β,altβ,nondeg,sur,ke,pull,first,?_,rad,dim,dim.symm ▸ ev,?_⟩
  · intro F Y hy
    obtain ⟨g,hg,he⟩ := rep F Y hy
    rw [inj ((de F).trans he.symm)]
    exact ⟨hg,rule F Y hy⟩
  obtain ⟨O,_,hO,_,count⟩ := imageRankClaim C H hm A w ha hw sat
  have ke' : ker O = ker Ω := by
    ext F
    exact (hO F).trans (rad F).symm
  have ro := O.finrank_range_add_finrank_ker
  rw [ke'] at ro
  have rk : finrank K (range O) = finrank K (range Ω) :=
    Nat.add_right_cancel (ro.trans Ω.finrank_range_add_finrank_ker.symm)
  rw [rk,←dim] at count
  exact count

set_option maxHeartbeats 400000 in
theorem galeMergeClaim : GaleMergeClaim := by
  intro K V E W I U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A J B b orth sp ha hb ranks prof
  obtain ⟨_,w,hw,co,sat⟩ := complementarySat C H hm A J B b orth sp ha hb ranks
  have ew : (fun i => b.toLinearMap.flip (B (J i))) = fun i => (w i).comp (C i) :=
    funext fun i => LinearMap.ext (fun z => (hw i z).symm)
  rw [ew]
  exact mergeClaim C H hm A w ha co sat prof
end F22
