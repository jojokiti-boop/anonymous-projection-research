import Extend23Target
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace F23
open Cardinal

/-- Keep the given entries fixed and take fresh entries from the remainder
of a transcendence basis. Even the case of no original entries is covered. -/
theorem extendClaim : ExtendClaim := by
  intro D I _ _ h hh
  have hi : AlgebraicIndependent ℚ h := hh
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range h) from hi.coe_range)
  have hInf : s.Infinite := by
    intro hfin
    letI := hfin.fintype
    let L := IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))
    haveI : Countable L := Cardinal.mk_le_aleph0_iff.mp
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
        (max_le (max_le Cardinal.mk_le_aleph0 (Set.finite_range _).countable.le_aleph0) le_rfl))
    haveI : Algebra.IsAlgebraic L ℝ := hb.isAlgebraic_field
    exact Cardinal.not_countable_real ((Algebraic.countable L ℝ).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  obtain ⟨f⟩ := nonempty_embedding_nat I
  let e := f.trans ((hInf.diff (Set.finite_range h)).natEmbedding _)
  let t : I → ℝ := fun i => (e i).val
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  have hj : Function.Injective (Sum.elim h t) := hi.injective.sumElim ht (by
    intro a b he
    exact (e b).property.2 ⟨a, he⟩)
  refine ⟨t, ?_⟩
  change AlgebraicIndependent ℚ (Sum.elim h t)
  refine (algebraicIndependent_subtype_range hj).mp (AlgebraicIndependent.mono ?_ hb.1)
  rintro _ ⟨a | b, rfl⟩
  · exact hs ⟨a, rfl⟩
  · exact (e b).property.1

end F23
