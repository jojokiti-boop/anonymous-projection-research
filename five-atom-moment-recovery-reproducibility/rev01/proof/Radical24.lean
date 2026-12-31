import Radical24Target
open Module LinearMap F23
noncomputable section
namespace F24

private theorem isotropic24 {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (q : V ≃ₗ[ℝ] Dual ℝ V) (W : Submodule ℝ V)
    (iso : ∀ x ∈ W, ∀ y ∈ W, q x y = 0) : finrank ℝ W ≤ 1 := by
  let f := q.toLinearMap.comp W.subtype
  have inj : Function.Injective f := q.injective.comp W.subtype_injective
  have sub : range f ≤ W.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (iso x x.property)
  have lo := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at lo
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

set_option maxHeartbeats 700000 in
theorem radicalClaim : RadicalClaim := by
  intro S b four sym three
  let R := restrict24 b S
  have sy (x y : S) : R x y = R y x := sym _ _
  let V := Fin 3 → ℝ
  have dim : finrank ℝ V = 3 := by simp [V]
  letI : Module.Free ℝ ↥(range R) := Module.Free.of_divisionRing ℝ ↥(range R)
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (range R) V (three.trans dim.symm)
  let P := e.toLinearMap.comp R.rangeRestrict
  have onto : Function.Surjective P := e.surjective.comp R.surjective_rangeRestrict
  obtain ⟨j,hj⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  have inv (u : V) : P (j u) = u := LinearMap.congr_fun hj u
  have same (x : S) : R (j (P x)) = R x := congrArg Subtype.val (e.injective (inv (P x)))
  let Q := (R.comp j).compl₂ j
  have rep (x y : S) : Q (P x) (P y) = R x y := by
    change R (j (P x)) (j (P y)) = _
    rw [same,sy,same,sy]
  have inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro u h
    obtain ⟨x,rfl⟩ := onto u
    have hz : R x = 0 := by
      apply LinearMap.ext
      intro y
      rw [← rep,h,LinearMap.zero_apply,LinearMap.zero_apply]
    have h0 : R.rangeRestrict x = 0 := Subtype.ext hz
    exact (congrArg e h0).trans (map_zero _)
  have sur : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  let q := LinearEquiv.ofBijective Q ⟨inj,sur⟩
  have kd : finrank ℝ (ker P) = 1 := by
    have eq := P.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr onto,finrank_top,dim,four] at eq
    omega
  refine ⟨P,q,onto,(fun x y => sy (j x) (j y)),rep,?_,?_⟩
  · have nz : ker P ≠ ⊥ := by
      intro h
      rw [h,finrank_bot] at kd
      contradiction
    obtain ⟨w,hw,h⟩ := (Submodule.ne_bot_iff _).mp nz
    exact ⟨w,h,hw⟩
  · intro L iso
    let F := P.comp L.subtype
    have lo : finrank ℝ (range F) ≤ 1 := by
      apply isotropic24 dim q
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact (rep x y).trans (iso x x.property y y.property)
    have eq := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := L) (V₂ := V) F
    change finrank ℝ (range F) + finrank ℝ (ker F) = finrank ℝ L at eq
    let W := (ker F).map L.subtype
    have dimW : finrank ℝ W = finrank ℝ (ker F) := L.finrank_map_subtype_eq _
    have wk : W ≤ ker P := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    have wl : W ≤ L := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have hi := Submodule.finrank_mono wk
    refine ⟨by omega, ?_⟩
    intro two
    have full : W = ker P := Submodule.eq_of_le_of_finrank_le wk (by omega)
    exact full ▸ wl

end F24
