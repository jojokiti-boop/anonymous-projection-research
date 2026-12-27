import Delete

/-!
Rank gain after one erased row, for partial as well as full coverings.
The old evaluated spaces are S and T. The enlarged degree space is U.
-/

namespace Erasure
noncomputable section
open Module

variable {K ι : Type*} [Field K] [Fintype ι]

def observe (T : Submodule K (ι → K)) (A : Set ι) : T →ₗ[K] (A → K) where
  toFun f := fun i => f.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree j and degree j-1 contribute complementary spaces on all
vertices that have neighbours. Edges may overlap. -/
theorem gain_partial (R : ι → ι → Prop) (A : Set ι)
    (cover : ∀ i ∈ A, ∃ j, R i j)
    (S T U : Submodule K (ι → K))
    (flatS : ∀ s ∈ S, ∀ i j, R i j → s i = s j)
    (flatT : ∀ t ∈ T, ∀ i j, R i j → t i = t j)
    (inc : S ≤ U) (q : ι → K) (sep : ∀ i j, R i j → q i ≠ q j)
    (mul : ∀ t ∈ T, q*t ∈ U) :
    finrank K S + finrank K (LinearMap.range (observe T A)) ≤ finrank K U := by
  let M : S × T →ₗ[K] U := {
    toFun := fun x => ⟨x.1.val + q*x.2.val, U.add_mem (inc x.1.property) (mul _ x.2.property)⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]
      ac_rfl
    map_smul' := by
      intro a x
      apply Subtype.ext
      funext i
      simp [smul_add] }
  have observe_zero (x : LinearMap.ker M) : observe T A x.val.2 = 0 := by
    funext i
    obtain ⟨j,h⟩ := cover i i.property
    have eq (l : ι) : x.val.1.val l + q l * x.val.2.val l = 0 :=
      congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp x.property)) l
    have t := eq j
    rw [← flatS _ x.val.1.property i j h, ← flatT _ x.val.2.property i j h] at t
    exact (mul_eq_zero.mp (show (q i - q j) * x.val.2.val i = 0 from by
      rw [sub_mul]; exact sub_eq_zero.mpr (add_left_cancel ((eq i).trans t.symm)))).resolve_left
      (sub_ne_zero.mpr (sep _ _ h))
  let f : LinearMap.ker M →ₗ[K] LinearMap.ker (observe T A) := {
    toFun := fun x => ⟨x.val.2,LinearMap.mem_ker.mpr (observe_zero x)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    have g : x.val.2 = y.val.2 := congrArg Subtype.val h
    have e : x.val.1.val + q*x.val.2.val = y.val.1.val + q*y.val.2.val :=
      congrArg Subtype.val ((LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm)
    rw [g] at e
    exact Subtype.ext (Prod.ext (Subtype.ext (add_right_cancel e)) g)
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := (observe T A).finrank_range_add_finrank_ker
  have c := M.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at c
  have e := Submodule.finrank_le (LinearMap.range M)
  omega

theorem gain_full (R : ι → ι → Prop) (cover : ∀ i, ∃ j, R i j)
    (S T U : Submodule K (ι → K))
    (flatS : ∀ s ∈ S, ∀ i j, R i j → s i = s j)
    (flatT : ∀ t ∈ T, ∀ i j, R i j → t i = t j)
    (inc : S ≤ U) (q : ι → K) (sep : ∀ i j, R i j → q i ≠ q j)
    (mul : ∀ t ∈ T, q*t ∈ U) :
    finrank K S + finrank K T ≤ finrank K U := by
  have p := gain_partial R Set.univ (fun i _ => cover i) S T U flatS flatT inc q sep mul
  have f : Function.Injective (observe T Set.univ) :=
    fun x y h => Subtype.ext (funext (fun i => congrFun h ⟨i,Set.mem_univ i⟩))
  rw [LinearMap.finrank_range_of_inj f] at p
  exact p

/-- Avoid all edge equalities simultaneously. The hypothesis requires a
separate witness per edge, which may depend on the edge. -/
theorem avoid_edges [Infinite K] (R : ι → ι → Prop) (V : Submodule K (ι → K))
    (sep : ∀ i j, R i j → ∃ v ∈ V, v i ≠ v j) :
    ∃ q ∈ V, ∀ i j, R i j → q i ≠ q j := by
  classical
  let E := Finset.univ.filter (fun e : ι × ι => R e.1 e.2)
  suffices aux : ∀ F : Finset (ι × ι), F ⊆ E → ∃ q ∈ V, ∀ e ∈ F, q e.1 ≠ q e.2 by
    obtain ⟨q,h,g⟩ := aux E (Finset.Subset.refl _)
    exact ⟨q,h,fun i j e => g (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨0,V.zero_mem,by simp⟩
  | @insert a F ha ih =>
    intro sub
    have r := (Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2
    obtain ⟨p,hp,gp⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
    obtain ⟨v,hv,gv⟩ := sep _ _ r
    let bad (e : ι × ι) := (p e.2 - p e.1)/(v e.1 - v e.2)
    obtain ⟨t,ht⟩ := Finset.exists_notMem ((insert a F).image bad)
    refine ⟨p+t • v,V.add_mem hp (V.smul_mem t hv),?_⟩
    intro e he eq
    change p e.1 + t*v e.1 = p e.2 + t*v e.2 at eq
    by_cases h : v e.1 = v e.2
    · rw [h] at eq
      rcases Finset.mem_insert.mp he with rfl|h'
      · exact gv h
      exact gp e h' (add_right_cancel eq)
    apply ht
    refine Finset.mem_image.mpr ⟨e,he,(div_eq_iff (sub_ne_zero.mpr h)).mpr ?_⟩
    linear_combination -eq

end
end Erasure
