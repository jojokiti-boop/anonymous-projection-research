import Image22Target

noncomputable section
open Module LinearMap F18 F19 F21
namespace F22

/- Restrict C to the image and compare with C ∘ A. No injectivity of A. -/
theorem imageSlice {K V E W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] (A : V →ₗ[K] E) (C : E →ₗ[K] W) :
    finrank K (ker (C.comp A)) + finrank K (range A) =
      finrank K V + finrank K (range A ⊓ ker C : Submodule K E) := by
  have h := (C.comp A).finrank_range_add_finrank_ker
  have q := (C.comp (range A).subtype).finrank_range_add_finrank_ker
  have r := Submodule.finrank_map_subtype_eq (range A)
    (ker (C.comp (range A).subtype))
  rw [ker_comp,Submodule.map_comap_eq,Submodule.range_subtype] at r
  rw [range_comp,Submodule.range_subtype,ker_comp,←r] at q
  rw [range_comp] at h
  omega

private theorem imageFeasible {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W]
    (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E)
    (w : I → W →ₗ[K] K)
    (sat : ∀ Y, Y ∈ feasible21 C H A w ↔ ∀ v, Y v ∈ range A) :
    finrank K (feasible21 C H A w) = finrank K V * finrank K (range A) := by
  let T : (V →ₗ[K] range A) →ₗ[K] (V →ₗ[K] E) :=
    { toFun L := (range A).subtype.comp L
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective T := by
    intro f g eq
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.ext_iff.mp eq v)
  have im : range T = feasible21 C H A w := by
    apply le_antisymm
    · rintro _ ⟨L,rfl⟩
      exact (sat _).mpr fun v => (L v).property
    · intro Y h
      exact ⟨Y.codRestrict (range A) ((sat Y).mp h),rfl⟩
  rw [←im,finrank_range_of_inj inj]
  let e := Module.finBasis K V
  rw [←(e.constr (M' := range A) K).finrank_eq,finrank_pi_fintype]
  simp

set_option maxHeartbeats 700000 in
theorem imageRankClaim : ImageRankClaim := by
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw hs
  have ann := F18.cokernelClaim C H hm A (fun j => (w j).comp (C j)) ha
    (fun j t ht => by simp [ht]) hw
  have sat (Y : V →ₗ[K] E) : Y ∈ feasible21 C H A w ↔ ∀ v, Y v ∈ range A := by
    constructor
    · exact fun h v => hs _ (h.1 v)
    intro h
    constructor
    · intro v i
      obtain ⟨x,hx⟩ := h v
      rw [← hx]
      exact ann i x
    intro i
    obtain ⟨x,hx⟩ := h (H i)
    exact ⟨x,congrArg (C i) hx⟩
  obtain ⟨Ω,diag,rad,ev,rank,_⟩ := oddClaim C H hm A w ha hw
  refine ⟨Ω,diag,?_,ev,?_⟩
  · intro F
    rw [rad]
    exact exists_congr fun Y => and_congr (sat Y) (show _ ↔ _ from funext_iff)
  · have count := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i (_ : i ∈ Finset.univ) => imageSlice A (C i))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at count
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at count
    rw [imageFeasible C H A w sat,finrank_pi_fintype] at rank
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at rank
    omega

/- Factor a covector through its slot equations. This splitting and
the complementary-rank comparison below use the construction in F19.Bridge. -/
private theorem imageThrough {K E W : Type} [Field K] [AddCommGroup E] [Module K E]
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

/-- Intermediate factorization into slot covectors, with their common
kernel identified with the primal image. -/
theorem complementarySat :
  ∀ {K V E W I U : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    [AddCommGroup U] [Module K U]
    (C : I → E →ₗ[K] W) (H : I → V),
    (∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (J : I → U) (B : U →ₗ[K] E)
      (b : E ≃ₗ[K] (E →ₗ[K] K)),
    (∀ q : V →ₗ[K] U →ₗ[K] K, ∑ i, q (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    (∀ i, C i (A (H i)) = 0) →
    (∀ i z, C i z = 0 → b z (B (J i)) = 0) →
    finrank K (range A) + finrank K (range B) = finrank K E →
    (∀ z, z ∈ range A ↔ ∀ u, b z (B u) = 0) ∧
    ∃ w : I → W →ₗ[K] K, (∀ i z, w i (C i z) = b z (B (J i))) ∧
      (∀ Y : V →ₗ[K] E, ∑ i, w i (C i (Y (H i))) = 0) ∧
      (∀ z, (∀ i, w i (C i z) = 0) → z ∈ range A) := by
  classical
  intro K V E W I U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A J B b orth sp ha hb ranks
  let l : I → E →ₗ[K] K := fun i => b.toLinearMap.flip (B (J i))
  have co (Y : V →ₗ[K] E) : ∑ i, l i (Y (H i)) = 0 :=
    orth ((b.toLinearMap.comp Y).compl₂ B)
  have ann := F18.cokernelClaim C H hm A l ha hb co
  have via (z : E) (hz : ∀ i, l i z = 0) (u : U) : b z (B u) = 0 := by
    have m : Submodule.span K (Set.range J) ≤ ker ((b z).comp B) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hz i
    rw [sp] at m
    exact m (Submodule.mem_top : u ∈ (⊤ : Submodule K U))
  let f := b.toLinearMap.comp (range A).subtype
  have full : range f = (range B).dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨⟨_,v,rfl⟩,rfl⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨u,rfl⟩
      exact via _ (fun i => ann i v) u
    · have inj : Function.Injective f := fun _ _ h => Subtype.ext (b.injective h)
      rw [finrank_range_of_inj inj]
      have sz := Subspace.finrank_add_finrank_dualAnnihilator_eq (range B)
      exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (ranks.trans sz.symm))
  have sat (z : E) : z ∈ range A ↔ ∀ u, b z (B u) = 0 := by
    constructor
    · rintro ⟨v,rfl⟩
      exact via _ (fun i => ann i v)
    intro hz
    have incl : b z ∈ range f := by
      rw [full]
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨u,rfl⟩
      exact hz u
    obtain ⟨x,hx⟩ := incl
    exact (show x.val = z from b.injective hx) ▸ x.property
  choose w hw using fun i => imageThrough (C i) (l i) (hb i)
  refine ⟨sat,w,hw,?_,?_⟩
  · intro Y
    simp_rw [hw]
    exact co Y
  · intro z hz
    simp_rw [hw] at hz
    exact (sat z).mpr (via z hz)

theorem complementaryGaleClaim : ComplementaryGaleClaim := by
  intro K V E W I U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C H hm A J B b orth sp ha hb ranks
  obtain ⟨sat,w,_,hw,hs⟩ := complementarySat C H hm A J B b orth sp ha hb ranks
  exact ⟨sat,imageRankClaim C H hm A w ha hw hs⟩

end F22
