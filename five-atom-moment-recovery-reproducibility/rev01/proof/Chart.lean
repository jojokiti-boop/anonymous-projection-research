import ChartTarget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open Module LinearMap
namespace F19

theorem adjInv_acts {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (T : X →ₗ[K] X) (h : LinearMap.det T ≠ 0) :
    (∀ x, T (adjInv T x) = x) ∧ (∀ y, adjInv T (T y) = y) := by
  let m := LinearMap.toMatrixAlgEquiv (Module.finBasis K X)
  have hmat : m (adjInv T) = (LinearMap.det T)⁻¹ • (m T).adjugate := by
    change m ((LinearMap.det T)⁻¹ • m.symm (m T).adjugate) = _
    rw [map_smul, AlgEquiv.apply_symm_apply]
  have hd : (m T).det = LinearMap.det T := det_toMatrix (Module.finBasis K X) T
  constructor
  · have eq : T * adjInv T = 1 := by
      apply m.injective
      rw [map_mul,hmat,mul_smul_comm,Matrix.mul_adjugate,hd,inv_smul_smul₀ h,map_one]
    intro x
    exact LinearMap.ext_iff.mp eq x
  · have eq : adjInv T * T = 1 := by
      apply m.injective
      rw [map_mul,hmat,smul_mul_assoc,Matrix.adjugate_mul,hd,inv_smul_smul₀ h,map_one]
    intro y
    exact LinearMap.ext_iff.mp eq y

theorem chartAtClaim : ChartAtClaim := by
  intro K X W H _ _ _ _ _ _ _ _ P a maximal
  let U := range (P a)
  obtain ⟨s,hs⟩ := (P a).rangeRestrict.exists_rightInverse_of_surjective
    (P a).range_rangeRestrict
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let R := s.comp p
  have back (x) : P a (R (P a x)) = P a x := by
    let y : U := (P a).rangeRestrict x
    have py : p (P a x) = y := LinearMap.ext_iff.mp hp y
    change P a (s (p (P a x))) = _
    rw [py]
    exact congrArg Subtype.val (LinearMap.ext_iff.mp hs y)
  refine ⟨R,back,?_,?_⟩
  · simp [chartMap,LinearMap.det_id]
  intro h hh
  let T := chartMap P a R h
  obtain ⟨right,left⟩ := adjInv_acts T hh
  have into (y) (hy : P h y = 0) : P a (T y) = 0 := by
    change P a (y - R (P a y - P h y)) = 0
    rw [hy,sub_zero,map_sub,back,sub_self]
  let g : ker (P h) →ₗ[K] ker (P a) :=
    (T.comp (ker (P h)).subtype).codRestrict _ (fun y => into y y.property)
  have inj : Function.Injective g := by
    intro x y eq
    apply Subtype.ext
    exact Function.LeftInverse.injective (show Function.LeftInverse (adjInv T) T from left)
      (congrArg Subtype.val eq)
  have sz' := (range g).finrank_le
  rw [finrank_range_of_inj inj] at sz'
  have ha := (P a).finrank_range_add_finrank_ker
  have hp' := (P h).finrank_range_add_finrank_ker
  have bound := maximal h
  have eq : finrank K (range (P a)) = finrank K (range (P h)) := by omega
  have onto : Function.Surjective g := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_range_of_inj inj]
    omega
  refine ⟨fun b => (maximal b).trans_eq eq,?_,fun y hy => ⟨into y hy,left y⟩⟩
  intro x hx
  obtain ⟨y,hy⟩ := onto ⟨x,hx⟩
  have rel : T y = x := congrArg Subtype.val hy
  refine ⟨?_,right x⟩
  change P h (adjInv T x) = 0
  rw [← rel,left]
  exact y.property

theorem chartClaim : ChartClaim := by
  classical
  intro K X W H _ _ _ _ _ _ _ _ P
  have existsDim : ∃ d, ∃ h, finrank K (ker (P h)) = d := ⟨_,0,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec existsDim
  refine ⟨a,chartAtClaim P a ?_⟩
  intro b
  have h : Nat.find existsDim ≤ finrank K (ker (P b)) := Nat.find_min' existsDim ⟨b,rfl⟩
  have pa := (P a).finrank_range_add_finrank_ker
  have pb := (P b).finrank_range_add_finrank_ker
  omega

end F19
