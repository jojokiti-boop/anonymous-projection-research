import LineRank24Target
import RadBound24
open Module LinearMap F21 F22 F23 Finset
open scoped Classical
noncomputable section
namespace F24

set_option maxHeartbeats 1000000 in
theorem lineRankClaim : LineRankClaim := by
  intro I X Y _ _ _ _ _ _ _ x y s good
  let R := range (pairedEval24 x y)
  let v : I → Module.Dual ℝ R := fun i => (LinearMap.proj i).comp R.subtype
  suffices indep : LinearIndependent ℝ (fun i : s => v i.val) by
    have h := indep.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at h
    exact h
  rw [Fintype.linearIndependent_iff]
  intro c eq j
  by_contra hj
  -- Restrict the relation to its nonzero support, preserving original labels.
  let d (i : I) := if h : i ∈ s then c ⟨i,h⟩ else 0
  let t := s.filter (fun i => d i ≠ 0)
  have tj : j.val ∈ t := mem_filter.mpr ⟨j.property,by simpa [d,j.property] using hj⟩
  have hsum : ∑ i : t, d i.val • v i.val = 0 := by
    rw [← sum_subtype t (p := fun a => a ∈ t) (fun _ => Iff.rfl) (fun a => d a • v a)]
    unfold t
    rw [sum_filter_of_ne (p := fun a => d a ≠ 0) (fun a _ h => fun e => h (by rw [e,zero_smul]))]
    rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun a => a ∈ s)
      (fun _ => Iff.rfl) (fun a => d a • v a)]
    simpa [d] using eq
  -- Contract against arbitrary decomposable bilinear forms.
  have h := tensorRankClaim (K := ℝ) (fun i : t => x i.val) (fun i : t => y i.val)
    (fun i => d i.val) (fun i => (mem_filter.mp i.property).2) (by
      intro f
      rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro g
      have e := DFunLike.congr_fun hsum ((pairedEval24 x y).rangeRestrict (f.smulRight g))
      rw [LinearMap.sum_apply, LinearMap.zero_apply] at e
      simpa only [map_sum, map_smul, LinearMap.smul_apply, v, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.proj_apply,
        pairedEval24, LinearMap.coe_mk, AddHom.coe_mk, smulRight_apply, smul_eq_mul,
        mul_assoc] using e)
  rw [Fintype.card_coe] at h
  have contra := good t (filter_subset _ _) ⟨_,tj⟩
  rw [Set.image_eq_range, Set.image_eq_range] at contra
  exact Nat.not_le.mpr contra h

set_option maxHeartbeats 1000000 in
theorem slotBoundClaim : SlotBoundClaim := by
  intro I J W _ _ _ C S T b ds dt ortho null a x y hx hy
  obtain ⟨f, inj, van⟩ := tangentPair24 C S T b ds dt ortho null
  have incl : range f ≤ ker (pairedEval24 x y) := by
    rintro _ ⟨u,rfl⟩
    exact mem_ker.mpr (funext (fun j => van u (a j) (x j) (y j) (hx j) (hy j)))
  have le := Submodule.finrank_mono incl
  rw [finrank_range_of_inj inj] at le
  have count := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := S →ₗ[ℝ] Module.Dual ℝ T) (V₂ := J → ℝ) (pairedEval24 x y)
  rw [finrank_linearMap, Subspace.dual_finrank_eq, ds, dt] at count
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left le _).trans count.le

end F24
