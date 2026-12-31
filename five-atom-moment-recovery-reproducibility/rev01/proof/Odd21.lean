import Odd21Target

noncomputable section
open Module LinearMap F18 F19
namespace F21

private theorem oddMap {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (P : Submodule K V) (h : ker f ≤ P) :
    finrank K (P.map f) + finrank K (ker f) = finrank K P := by
  let U := ker (f.comp P.subtype)
  have hin : Function.Injective (P.subtype.comp U.subtype) :=
    P.subtype_injective.comp U.subtype_injective
  have a := finrank_range_of_inj hin
  rw [range_comp,Submodule.range_subtype] at a
  unfold U at a
  rw [ker_comp,Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr h] at a
  have b := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [range_comp,Submodule.range_subtype,ker_comp,← a] at b
  exact b

private theorem oddSlice {K V E W I : Type} [Field K] [AddCommGroup V] [Module K V]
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

set_option maxHeartbeats 700000 in
theorem oddClaim : OddClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw
  let p : (I → W) →ₗ[K] K :=
    { toFun z := ∑ i, w i (z i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  obtain ⟨O,first,rule,diag,_,ev⟩ :=
    @skewClaim K (I → V) (V →ₗ[K] E) (I → W) _ _ _ _ _ _ _ _ _ _ _
      (family (V := V) C) H hm A p (funext ha) hw
  let M := incidence C H
  let L := (family C).flip A
  let P := feasible21 C H A w
  have rad (F : I → V) : F ∈ ker O ↔ ∃ Y ∈ P, M Y = L F := by
    constructor
    · intro hF
      obtain ⟨Y,hY⟩ := first F
      refine ⟨Y,⟨?_,?_⟩,hY⟩
      · intro v i
        have hz := (rule F Y hY (fun j => if j=i then v else 0)).symm
        rw [mem_ker.mp hF,zero_apply] at hz
        simpa [p,family,incidence,apply_ite] using hz
      intro i
      exact ⟨F i,(congrFun hY i).symm⟩
    · rintro ⟨Y,hY,eq⟩
      apply mem_ker.mpr
      apply LinearMap.ext
      intro F'
      rw [rule F Y eq]
      exact Finset.sum_eq_zero (fun i _ => hY.1 (F' i) i)
  have msub : ker M ≤ P := by
    intro Y hY
    have z (i) : C i (Y (H i)) = 0 := congrFun (mem_ker.mp hY) i
    refine ⟨?_,fun i => ⟨0,by simp [z i]⟩⟩
    intro v i
    exact @F18.cokernelClaim K V E W I _ _ _ _ _ _ _ _ _ _ C H hm Y
      (fun j => (w j).comp (C j)) z (fun j t ht => by simp [ht]) hw i v
  have lsub : ker L ≤ ker O := by
    intro F hF
    exact (rad F).mpr ⟨0,P.zero_mem,(map_zero _).trans (mem_ker.mp hF).symm⟩
  have same : P.map M = (ker O).map L := by
    apply le_antisymm
    · rintro _ ⟨Y,hY,rfl⟩
      choose F hF using hY.2
      have eq : L F = M Y := funext hF
      exact ⟨F,(rad F).mpr ⟨Y,hY,eq.symm⟩,eq⟩
    rintro _ ⟨F,hF,rfl⟩
    exact (rad F).mp hF
  have m := oddMap M P msub
  have l := oddMap L (ker O) lsub
  have z := O.finrank_range_add_finrank_ker
  have s : finrank K (ker L) = ∑ i, finrank K (ker ((C i).comp A)) := oddSlice C A
  rw [same] at m
  rw [s] at l
  have rank : finrank K (range O) +
      (finrank K P + ∑ i, finrank K (ker ((C i).comp A))) =
      finrank K (I → V) + finrank K (ker M) := by omega
  refine ⟨O,diag,rad,ev,rank,?_⟩
  intro balanced
  change finrank K P + ∑ i, finrank K (ker ((C i).comp A)) = finrank K (I → V) at balanced
  change Even (finrank K (ker M)) ∧ finrank K (ker M) ≠ 1
  obtain ⟨j,hj⟩ := ev
  exact ⟨⟨j,by omega⟩,by omega⟩

end F21
