import Differential23Target
import Grass23
import Free23

noncomputable section
open Module LinearMap F18 F19 F22
namespace F23

theorem incidenceDiff23 {I V E W : Type} [Fintype E] (C : I → RMap E W)
    (c : fixed23 ℚ C) (H : I → V → ℝ) (A : RMap V E) (ha : ∀ i, C i (A (H i)) = 0)
    (d : Derivation ℚ ℝ ℝ) (i : I) :
    C i (derivMap23 d A (H i) + A (fun j => d (H i j))) = 0 := by
  change C i (((fun e => d (A (H i) e)) - A _) + A _) = 0
  rw [sub_add_cancel, commute23 C c, ha i]
  exact funext fun _ => map_zero d

-- The counting argument of Balance22, isolated from its choice of lifts.
-- This step alone works over any field.
private theorem allSlices23 {K V E W I : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] [Fintype I]
    (C : I → E →ₗ[K] W) (A : V →ₗ[K] E) :
    finrank K (ker ((family C).flip A)) = ∑ i, finrank K (ker ((C i).comp A)) := by
  let e : (∀ i, slice C A i) →ₗ[K] (I → V) :=
    { toFun x i := (x i).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective e := fun _ _ h => funext (fun i => Subtype.ext (congrFun h i))
  have kr : range e = ker ((family C).flip A) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact mem_ker.mpr (funext (fun i => (x i).property))
    · intro x hx
      exact ⟨fun i => ⟨x i,congrFun (mem_ker.mp hx) i⟩,rfl⟩
  rw [←kr,finrank_range_of_inj inj,finrank_pi_fintype]
  rfl

set_option maxHeartbeats 1700000 in
theorem liftBalance23 {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E)
    (ha : ∀ i, C i (A (H i)) = 0)
    (lifts : ∀ F, ∃ Y, incidence C H Y = incidence C F A)
    (allrep : ∀ F Y, incidence C H Y = incidence C F A → ∃ g, represents22 C A g Y) :
    finrank K (tangent22 C (range A)) + finrank K V * finrank K (range A) +
      (∑ i, finrank K (range A ⊓ ker (C i) : Submodule K E)) =
      Fintype.card I * finrank K (range A) + finrank K (ker (incidence C H)) := by
  classical
  let S := range A
  let D := tangent22 C S
  let M := incidence C H
  let L := (family C).flip A
  obtain ⟨s,hs⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  have back (v : E ⧸ S) : S.mkQ (s v) = v := LinearMap.ext_iff.mp hs v
  let Z : ((V →ₗ[K] S) × D) →ₗ[K] (V →ₗ[K] E) :=
    { toFun p := (S.subtype.comp p.1) + s.comp (p.2.val.comp A.rangeRestrict)
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_add] }
  have rep (p : (V →ₗ[K] S) × D) : represents22 C A p.2 (Z p) := by
    intro v
    change S.mkQ ((p.1 v).val + s (p.2.val (A.rangeRestrict v))) = _
    have t : S.mkQ (p.1 v).val = 0 :=
      mem_ker.mp (by rw [Submodule.ker_mkQ]; exact (p.1 v).property)
    rw [map_add,t,zero_add,back]
  have inj : Function.Injective Z := by
    intro p q h
    have h2 : p.2 = q.2 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (range_eq_top.mp A.range_rangeRestrict) x
      rw [← rep p v,← rep q v,h]
    apply Prod.ext _ h2
    apply LinearMap.ext
    intro v
    have e := LinearMap.ext_iff.mp h v
    apply Subtype.ext
    change (p.1 v).val + s (p.2.val (A.rangeRestrict v)) =
      (q.1 v).val + s (q.2.val (A.rangeRestrict v)) at e
    rw [h2] at e
    exact add_right_cancel e
  have inside (Y : V →ₗ[K] E) (g : D) (h : represents22 C A g Y) : Y ∈ range Z := by
    let X := Y - s.comp (g.val.comp A.rangeRestrict)
    have hx (v) : X v ∈ S := by
      apply (show ker S.mkQ ≤ S from le_of_eq (Submodule.ker_mkQ S))
      rw [mem_ker]
      change S.mkQ (Y v - s (g.val (A.rangeRestrict v))) = 0
      rw [map_sub,back,h v,sub_self]
    refine ⟨(X.codRestrict S hx,g),?_⟩
    apply LinearMap.ext
    intro v
    exact sub_add_cancel _ _
  let P := M.comp Z
  have sub : range P ≤ range L := by
    rintro _ ⟨p,rfl⟩
    have per (i) : ∃ v, C i (A v) = C i (Z p (H i)) := by
      obtain ⟨y,hy,eq⟩ := p.2.property i (A.rangeRestrict (H i)) (ha i)
      have hom : Z p (H i) - y ∈ S := by
        apply (show ker S.mkQ ≤ S from le_of_eq (Submodule.ker_mkQ S))
        rw [mem_ker,map_sub,rep p,eq,sub_self]
      obtain ⟨v,hv⟩ := hom
      exact ⟨v,by rw [hv,map_sub,mem_ker.mp hy,sub_zero]⟩
    choose F hf using per
    exact ⟨F,funext hf⟩
  let B := Z.comp (ker P).subtype
  have kb : range B ≤ ker M := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have rb : finrank K (range B) = finrank K (ker P) :=
    finrank_range_of_inj (inj.comp (ker P).subtype_injective)
  have u := P.finrank_range_add_finrank_ker
  have u' : finrank K (V →ₗ[K] S) = finrank K V * finrank K S := by
    let e := Module.finBasis K V
    rw [←(e.constr (M' := S) K).finrank_eq,finrank_pi_fintype]
    simp
  rw [finrank_prod,u'] at u
  have y := L.finrank_range_add_finrank_ker
  have ks : finrank K (ker L) = ∑ i, finrank K (ker ((C i).comp A)) := allSlices23 C A
  rw [ks,finrank_pi_fintype] at y
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ Finset.univ) => imageSlice A (C i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at count
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at count y
  have ep : range P = range L := by
    apply le_antisymm sub
    rintro _ ⟨F,rfl⟩
    obtain ⟨Y,hy⟩ := lifts F
    obtain ⟨g,hg⟩ := allrep F Y hy
    obtain ⟨p,rfl⟩ := inside Y g hg
    exact ⟨p,hy⟩
  have eb : range B = ker M := by
    apply le_antisymm kb
    intro Y hy
    obtain ⟨g,hg⟩ := allrep 0 Y ((mem_ker.mp hy).trans (map_zero L).symm)
    obtain ⟨p,rfl⟩ := inside Y g hg
    exact ⟨⟨p,hy⟩,rfl⟩
  rw [ep] at u
  rw [eb] at rb
  dsimp only [D,S,M] at u rb
  omega

theorem differentialClaim : DifferentialClaim := by
  intro I V E W _ _ _ _ C c H hH A ha motion
  obtain ⟨T,hT⟩ := actionClaim C c (range A)
  have allrep (F Y) (hy : incidence C H Y = incidence C F A) :
      ∃ g, represents22 C A g Y := by
    obtain ⟨d,_,hd⟩ := motion (-F) Y (fun i => by
      change C i (Y (H i) + A (-F i)) = 0
      rw [map_neg, ← sub_eq_add_neg, map_sub, sub_eq_zero]
      exact congrFun hy i)
    refine ⟨T d, fun v => ?_⟩
    rw [hT]
    change (range A).mkQ (Y v) = (range A).mkQ (fun e => d (A v e))
    rw [hd, map_add, (quotientZero23 _ _).mpr (mem_range_self A _), add_zero]
  have lifts (F : I → V → ℝ) : ∃ Y, incidence C H Y = incidence C F A := by
    obtain ⟨d,hd⟩ := prescribeClaim _ (algebraic23 _ hH) (Function.uncurry (-F))
    refine ⟨derivMap23 d A, funext fun i => ?_⟩
    have eq := incidenceDiff23 C c H A ha d i
    have neg : (fun j => d (H i j)) = -F i := funext fun j => hd (i,j)
    rw [neg, map_neg, ← sub_eq_add_neg, map_sub, sub_eq_zero] at eq
    exact eq
  exact ⟨liftBalance23 C H A ha lifts allrep, allrep⟩

end F23
