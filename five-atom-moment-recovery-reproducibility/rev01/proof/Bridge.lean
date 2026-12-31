import BridgeTarget
open Module LinearMap F18
namespace F19

private theorem through {K E W : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] (C : E →ₗ[K] W) (l : E →ₗ[K] K)
    (h : ∀ z, C z = 0 → l z = 0) : ∃ g : W →ₗ[K] K, ∀ z, g (C z) = l z := by
  obtain ⟨s,hs⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  obtain ⟨p,hp⟩ := (range C).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (range C).subtype_injective)
  refine ⟨l.comp (s.comp p),?_⟩
  intro z
  change l (s (p (C z))) = l z
  rw [show p (C z) = C.rangeRestrict z from LinearMap.ext_iff.mp hp (C.rangeRestrict z)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (C.rangeRestrict z))

theorem galeFourClaim : GaleFourClaim := by
  classical
  intro K V E W U _ _ _ _ _ _ _ _ _ _ _ _ _ _ C
  obtain ⟨a,R,chart,exclude⟩ := @openFourClaim K V E W _ _ _ _ _ _ _ _ _ _ _ _ C
  refine ⟨a,R,chart,?_⟩
  intro H ht A J D b orth sp ha hd ranks
  let l : Fin 8 → E →ₗ[K] K := fun i => b.toLinearMap.flip (D (J i))
  have co (B : V →ₗ[K] E) : ∑ i, l i (B (H i)) = 0 :=
    orth ((b.toLinearMap.comp B).compl₂ D)
  have mx := (chart.2.2 H ht).1
  have ann := F18.cokernelClaim C H mx A l ha hd co
  let f := b.toLinearMap.comp (range A).subtype
  have full : range f = (range D).dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨⟨_,v,rfl⟩,rfl⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨u,rfl⟩
      have m : Submodule.span K (Set.range J) ≤ ker ((b (A v)).comp D) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact ann i v
      rw [sp] at m
      exact m (Submodule.mem_top : u ∈ (⊤ : Submodule K U))
    · have inj : Function.Injective f := fun _ _ h => Subtype.ext (b.injective h)
      rw [finrank_range_of_inj inj]
      have sz := Subspace.finrank_add_finrank_dualAnnihilator_eq (range D)
      exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (ranks.trans sz.symm))
  choose w hw using fun i => through (C i) (l i) (hd i)
  apply exclude H ht A w ha
  · intro B
    simp_rw [hw]
    exact co B
  · intro z hz
    simp_rw [hw] at hz
    have incl : b z ∈ range f := by
      rw [full]
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨u,rfl⟩
      have m : Submodule.span K (Set.range J) ≤ ker ((b z).comp D) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hz i
      rw [sp] at m
      exact m (Submodule.mem_top : u ∈ (⊤ : Submodule K U))
    obtain ⟨x,hx⟩ := incl
    exact (show x.val = z from b.injective hx) ▸ x.property
end F19
