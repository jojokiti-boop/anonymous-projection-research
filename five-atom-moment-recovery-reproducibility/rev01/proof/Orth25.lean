import Symmetry25Target
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

variable {X E W : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup W] [Module ℝ W]

def perp25 (q : X ≃ₗ[ℝ] Dual ℝ X) (L : Submodule ℝ X) :=
  L.dualAnnihilator.comap q.toLinearMap

omit [FiniteDimensional ℝ X] in
theorem memPerp25 (q : X ≃ₗ[ℝ] Dual ℝ X) (L : Submodule ℝ X) (x : X) :
    x ∈ perp25 q L ↔ ∀ y ∈ L, q x y = 0 :=
  Submodule.mem_dualAnnihilator _

theorem perpRank25 (q : X ≃ₗ[ℝ] Dual ℝ X) (L : Submodule ℝ X) :
    finrank ℝ (perp25 q L) + finrank ℝ L ≤ finrank ℝ X := by
  have sub : (perp25 q L).map q.toLinearMap ≤ L.dualAnnihilator :=
    Submodule.map_comap_le _ _
  have le := Submodule.finrank_mono sub
  rw [LinearEquiv.finrank_map_eq] at le
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  omega

theorem small25 (q : X ≃ₗ[ℝ] Dual ℝ X) (L : Submodule ℝ X)
    (dim : finrank ℝ X = 4) (iso : ∀ x ∈ L, ∀ y ∈ L, q x y = 0) :
    finrank ℝ L ≤ 2 := by
  have sub : L ≤ perp25 q L := fun x hx => (memPerp25 _ _ _).mpr (iso x hx)
  have := Submodule.finrank_mono sub
  have h := perpRank25 q L
  omega

omit [FiniteDimensional ℝ E] in
theorem orthSection25 (S : Submodule ℝ E) (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : S ≃ₗ[ℝ] Dual ℝ S) (eq : ∀ x y : S, q x y = b x.val y.val) :
    ∃ j : (E ⧸ S) →ₗ[ℝ] E, (∀ t, S.mkQ (j t) = t) ∧
      ∀ t, ∀ y ∈ S, b (j t) y = 0 := by
  obtain ⟨r,hr⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  let p := q.symm.toLinearMap.comp ((b.comp r).compl₂ S.subtype)
  refine ⟨r - S.subtype.comp p,?_,?_⟩
  · intro t
    change S.mkQ (r t - (p t).val) = t
    rw [map_sub,(show S.mkQ (r t) = t from LinearMap.congr_fun hr t),
      (show S.mkQ (p t).val = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (p t).property),sub_zero]
  intro t y hy
  change b (r t - (p t).val) y = 0
  rw [map_sub,sub_apply,← eq (p t) ⟨y,hy⟩]
  simp only [p,comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact sub_self _

theorem cutPerp25 (q : X ≃ₗ[ℝ] Dual ℝ X) (C : X →ₗ[ℝ] W)
    (L : Submodule ℝ X) (h : ker C = L)
    (iso : ∀ x ∈ L, ∀ y ∈ L, q x y = 0) :
    finrank ℝ ((perp25 q L).map C) + 2 * finrank ℝ L ≤ finrank ℝ X := by
  let U := perp25 q L
  let f := C.comp U.subtype
  have sub : L ≤ U := fun x hx => (memPerp25 _ _ _).mpr (iso x hx)
  have e := U.finrank_map_subtype_eq (ker f)
  unfold f at e
  rw [ker_comp,Submodule.map_comap_eq,Submodule.range_subtype,h,inf_eq_right.mpr sub] at e
  have r := f.finrank_range_add_finrank_ker
  unfold f at r
  rw [range_comp,Submodule.range_subtype] at r
  have ek : finrank ℝ L = finrank ℝ (ker f) := by
    unfold f
    rw [ker_comp,h]
    exact e
  rw [← ek] at r
  have t := perpRank25 q L
  change finrank ℝ U + _ ≤ _ at t
  change finrank ℝ (U.map C) + 2 * finrank ℝ L ≤ _
  omega
end F25
