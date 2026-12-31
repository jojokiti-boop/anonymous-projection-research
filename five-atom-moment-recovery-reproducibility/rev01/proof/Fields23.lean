import Fields23Target
import Etale23
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
open Module LinearMap KaehlerDifferential
noncomputable section
namespace F23

variable {K F J : Type} [Field K] [Field F] [CharZero K] [Algebra K F]

theorem basisValues23 (x : J → F) (hx : IsTranscendenceBasis K x) (u : J → F) :
    ∃ d : Derivation K F F, ∀ j, d (x j) = u j := by
  let P := MvPolynomial J K
  letI := (MvPolynomial.aeval (R := K) x).toAlgebra
  haveI : IsScalarTower K P F := IsScalarTower.of_algebraMap_eq fun c =>
    ((MvPolynomial.aeval (R := K) x).commutes c).symm
  haveI : Algebra.FormallyEtale P F := polynomialEtale23 x hx
  let e := tensorKaehlerEquivOfFormallyEtale K P F
  let a := MvPolynomial.mkDerivation K u
  let l := a.liftKaehlerDifferential.liftBaseChange F
  refine ⟨(l.comp e.symm.toLinearMap).compDer (D K F), fun j => ?_⟩
  change l (e.symm (D K F (x j))) = u j
  have ex : x j = algebraMap P F (MvPolynomial.X j) := (MvPolynomial.aeval_X x j).symm
  rw [ex, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    MvPolynomial.mkDerivation_X]

theorem prescribeClaim : PrescribeClaim := by
  intro K F J _ _ _ _ x hx u
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (R := K) (s := Set.range x) hx.to_subtype_range
  let j : J → s := fun i => ⟨x i, hs (Set.mem_range_self _)⟩
  have ji : Function.Injective j := fun _ _ e => hx.injective (congrArg Subtype.val e)
  obtain ⟨d, hd⟩ := basisValues23 _ hb (Function.extend j u 0)
  exact ⟨d, fun i => (hd (j i)).trans (ji.extend_apply u 0 i)⟩

def evalD23 (K : Type) [Field K] {F J : Type} [Field F] [Algebra K F]
    (x : J → F) : Derivation K F F →ₗ[F] (J → F) where
  toFun d j := d (x j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem fieldClaim : FieldClaim := by
  classical
  intro K F U _ _ _ _ _ _ _ L T h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  let x : s → F := fun i => i.val.val
  have hx : AlgebraicIndependent K x := hs.1.map' (f := L.val) L.val.injective
  let q := evalD23 K x
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨d, hd⟩ := prescribeClaim x hx y
    exact ⟨d, funext hd⟩
  obtain ⟨f, hf⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  have inj : ker (T.rangeRestrict.comp f) = ⊥ := by
    rw [ker_eq_bot, injective_iff_map_eq_zero]
    intro u hu
    have z : T (f u) = 0 := congrArg Subtype.val hu
    have eq : q (f u) = u := DFunLike.congr_fun hf u
    rw [← eq]
    exact funext fun i => h (f u) z i.val
  rw [← hs.cardinalMk_eq_trdeg, finrank_eq_rank]
  exact ((Pi.linearIndependent_single_one s F).map' _ inj).cardinal_le_rank
end F23
