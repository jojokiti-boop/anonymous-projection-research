import Detect23Target
import Fields23
import Rank23
open Module LinearMap
namespace F23

theorem detectClaim : DetectClaim := by
  intro D _ x h
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let y : D → L := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  let R := Algebra.adjoin ℚ (Set.range y)
  haveI : Algebra.IsAlgebraic R L := by
    constructor
    intro a
    refine IntermediateField.adjoin_induction ℚ
      (p := fun z hz => IsAlgebraic R (⟨z,hz⟩ : L)) ?_ ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨i,rfl⟩
      exact isAlgebraic_algebraMap (A := L) (⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : R)
    · intro q
      exact isAlgebraic_algebraMap (A := L) (algebraMap ℚ R q)
    · intro a b ha hb ha' hb'
      exact ha'.add hb'
    · intro a ha ha'
      exact ha'.inv
    · intro a b ha hb ha' hb'
      exact ha'.mul hb'
  let T := evalD23 ℚ x
  have onto : Function.Surjective T := by
    intro u
    obtain ⟨d,hd⟩ := h u
    exact ⟨d,funext hd⟩
  have le := rankClaim L T (fun d hd => funext fun j => hd (y j))
  rw [range_eq_top.mpr onto, finrank_top, Module.finrank_pi, ← Cardinal.mk_fintype] at le
  have b := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y le
  exact b.1.map' (f := L.val) L.val.injective
end F23
