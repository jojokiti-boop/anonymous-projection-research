import Rank23Target
import Mathlib.Algebra.CharP.Algebra

namespace F23

/-- Vanishing on a transcendence basis propagates to the whole field.
Derivatives may take values outside that field. -/
theorem vanishBasis23 {K L M ι : Type} [Field K] [Field L] [CharZero K] [Algebra K L]
    [AddCommGroup M] [Module K M] [Module L M]
    (d : Derivation K L M) {v : ι → L} (hv : IsTranscendenceBasis K v)
    (h : ∀ i, d (v i) = 0) (x : L) : d x = 0 := by
  let S := IntermediateField.adjoin K (Set.range v)
  have hS (s : S) : d (s : L) = 0 := by
    refine IntermediateField.adjoin_induction K (p := fun z _ => d z = 0)
      ?_ d.map_algebraMap ?_ ?_ ?_ s.property
    · rintro _ ⟨i, rfl⟩
      exact h i
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro a _ ha
      rw [d.leibniz_inv, ha, smul_zero]
    · intro a b _ _ ha hb
      rw [d.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  letI : Module S M := Module.compHom M (algebraMap S L)
  let D : Derivation S L M :=
    { toLinearMap := {
        toFun := d
        map_add' := map_add d
        map_smul' := by
          intro s a
          change d ((s : L) * a) = (s : L) • d a
          rw [d.leibniz, hS s, smul_zero, add_zero] }
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := d.leibniz }
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  haveI : Algebra.IsAlgebraic S L := hv.isAlgebraic_field
  have hx := (IsSeparable.of_integral S x).aeval_derivative_ne_zero (minpoly.aeval S x)
  have eq := D.map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left hx

theorem rankClaim : RankClaim := by
  intro K F U _ _ _ _ _ _ _ L T hT
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  rw [← hs.cardinalMk_eq_trdeg]
  cases fintypeOrInfinite s with
  | inr hinf => exact (Cardinal.nat_lt_aleph0 _).le.trans (Cardinal.aleph0_le_mk s)
  | inl hfin =>
    obtain ⟨j, hj⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
    let E : Derivation K F F →ₗ[F] (s → F) :=
      { toFun d i := d ((i : L) : F)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hi : Function.Injective (E.comp j) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hz := hT (j y)
        (vanishBasis23 ((j y).compAlgebraMap L) hs (fun i => congrFun hy i))
      apply Subtype.ext
      change (y : U) = 0
      rw [← LinearMap.id_apply (R := F) y, ← hj]
      exact hz
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi] at hle
    rw [Cardinal.mk_fintype, Nat.cast_le]
    exact hle

end F23
