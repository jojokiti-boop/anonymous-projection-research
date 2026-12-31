import Exact23
import Real23Target
open Module LinearMap F22 F18
open scoped Classical
noncomputable section
namespace F23

/-- Every algebraic constant is already killed. Keep the function unchanged. -/
def enlarge23 (K : IntermediateField ℚ ℝ) (hk : ∀ a : K, IsAlgebraic ℚ (a : ℝ))
    (d : Derivation ℚ ℝ ℝ) : Derivation K ℝ ℝ where
  toLinearMap := {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro a x
      change d ((a : ℝ) * x) = (a : ℝ) * d x
      rw [d.leibniz, const23 d (hk a), smul_zero, add_zero, smul_eq_mul] }
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

theorem ontoClaim : OntoClaim := by
  intro I V E W _ C c H A ha motion K hk J _ p b hp
  let S := range A
  have ck : fixed23 K C := fun i e w => (c i e w).extendScalars (algebraMap ℚ K).injective
  obtain ⟨T, ht⟩ := actionClaim C ck S
  have onto : Function.Surjective T := by
    intro g
    obtain ⟨s,hs⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
    let Y := s.comp (g.val.comp A.rangeRestrict)
    have rep (v) : S.mkQ (Y v) = g.val (A.rangeRestrict v) :=
      DFunLike.congr_fun hs _
    have per (i) : ∃ v, C i (Y (H i) + A v) = 0 := by
      obtain ⟨y,hy,eq⟩ := g.property i (A.rangeRestrict (H i)) (ha i)
      have mem : y - Y (H i) ∈ S := by
        rw [← quotientZero23, map_sub, rep, eq, sub_self]
      obtain ⟨v,hv⟩ := mem
      exact ⟨v,by rw [hv, add_sub_cancel, mem_ker.mp hy]⟩
    choose U hu using per
    obtain ⟨d,_,hd⟩ := motion U Y hu
    refine ⟨enlarge23 K hk d, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (range_eq_top.mp A.range_rangeRestrict) x
    rw [ht]
    change S.mkQ (fun e => d (A v e)) = _
    rw [hd, map_add, rep, (quotientZero23 S _).mpr (mem_range_self A _), add_zero]
  rw [(exactClaim C S T ht p b hp).2, range_eq_top.mpr onto, finrank_top]
end F23
