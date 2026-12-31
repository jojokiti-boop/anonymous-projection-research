import Frame21Target

noncomputable section
open Module LinearMap F18 F19
open scoped Finset
namespace F21

/-- Replace each basis slot by a fixed fifth slot. Spanning of the
replacement set rules out a zero coordinate. -/
theorem frameChoiceClaim : FrameChoiceClaim := by
  classical
  intro K V _ _ _ _ k hk dim H fs s count
  obtain ⟨t,ts,ct⟩ := Finset.exists_subset_card_eq (show k ≤ #s by omega)
  obtain ⟨p,ps,pt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show #t < #s by omega)
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let f : Fin k ≃ ↥t := (Finset.equivFinOfCardEq ct).symm
  have lin := (fs t ct.le).comp f f.injective
  have size : Fintype.card (Fin k) = finrank K V := by rw [Fintype.card_fin,dim]
  let e := basisOfLinearIndependentOfCardEqFinrank lin size
  have col (j) : e j = H (f j) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank lin size) j
  refine ⟨e,fun j => ⟨f j,ts (f j).property,(col j).symm⟩,p,ps,?_⟩
  intro j h
  let r := insert p (t.erase (f j).val)
  have cr : #r = k := by
    unfold r
    rw [Finset.card_insert_of_notMem (fun h => pt (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem (f j).property,ct]
    omega
  letI : Nonempty ↥r := ⟨⟨p,Finset.mem_insert_self ..⟩⟩
  have top := (fs r cr.le).span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_coe,cr,dim])
  have bound : Submodule.span K (Set.range (fun i : r => H i)) ≤ ker (e.coord j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    change e.coord j (H i) = 0
    rcases Finset.mem_insert.mp hi with rfl | h'
    · exact h
    obtain ⟨ne,it⟩ := Finset.mem_erase.mp h'
    obtain ⟨a,ha⟩ := f.surjective ⟨i,it⟩
    have c : e a = H i := (col a).trans (congrArg (fun z : t => H z) ha)
    have neq : a ≠ j := by
      rintro rfl
      exact ne (congrArg Subtype.val ha.symm)
    rw [← c,Basis.coord_apply,Basis.repr_self_apply,if_neg neq]
  rw [top] at bound
  have impossible := mem_ker.mp (bound (Submodule.mem_top : e j ∈ (⊤ : Submodule K V)))
  simp [Basis.coord_apply] at impossible

variable {K V E W : Type} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] {k : ℕ}

private theorem fr_nonzero (hk : 0 < k) {H : Fin (2*k) → V}
    (fs : fullSpark21 (K := K) k H) (i) : H i ≠ 0 := by
  have h := fs {i} (by simpa using hk)
  exact h.ne_zero ⟨i,Finset.mem_singleton_self _⟩

private theorem fr_slot (C : Fin (2*k) → E →ₗ[K] W) {A : V →ₗ[K] E}
    (inj : Function.Injective A) (i) :
    slotDim21 C A i = finrank K (slice C A i) := by
  let U := slice C A i
  have hin : Function.Injective (A.comp U.subtype) := inj.comp U.subtype_injective
  have h := LinearMap.finrank_range_of_inj hin
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  unfold U slice at h
  rw [ker_comp,Submodule.map_comap_eq] at h
  exact h

/- The factorization and saturation steps are adapted from F19 Bridge.
The scalar-stabilizer computation below generalizes F19 Open. -/
private theorem fr_through {K E W : Type} [Field K] [AddCommGroup E] [Module K E]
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


theorem frameRankClaim : FrameRankClaim := by
  classical
  intro K V E W _ _ _ _ _ _ _ _ _ _ _ _ k hk dim dE C H J A D b mx fs orth sp null ha hD ia iD many
  have h0 := fr_nonzero hk fs
  have hd (i) (z) (h : C i z = 0) : b z (D (J i)) = 0 := null i z _ h (hD i)
  have ranks : finrank K (range A) + finrank K (range D) = finrank K E := by
    rw [finrank_range_of_inj ia,finrank_range_of_inj iD,dim,dE,two_mul]
  let l : Fin (2*k) → E →ₗ[K] K := fun i => b.toLinearMap.flip (D (J i))
  have co (B : V →ₗ[K] E) : ∑ i, l i (B (H i)) = 0 :=
    orth ((b.toLinearMap.comp B).compl₂ D)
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
      exact m (Submodule.mem_top : u ∈ (⊤ : Submodule K V))
    · have inj : Function.Injective f := fun _ _ h => Subtype.ext (b.injective h)
      rw [finrank_range_of_inj inj]
      have sz := Subspace.finrank_add_finrank_dualAnnihilator_eq (range D)
      exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (ranks.trans sz.symm))
  choose w hw using fun i => fr_through (C i) (l i) (hd i)

  have hw' (B : V →ₗ[K] E) : ∑ i, w i (C i (B (H i))) = 0 := by
    simp_rw [hw]
    exact co B
  have sat (z : E) (hz : ∀ i, w i (C i z) = 0) : z ∈ range A := by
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
      exact m (Submodule.mem_top : u ∈ (⊤ : Submodule K V))
    obtain ⟨x,hx⟩ := incl
    exact (show x.val = z from b.injective hx) ▸ x.property

  obtain ⟨Ω,alt,eq,ev⟩ := incClaim C H mx A w ha hw' sat
  refine ⟨Ω,alt,eq,ev,?_⟩
  let slots := Finset.univ.filter (fun i => slotDim21 C A i = 1)
  have line (i) (hi : i ∈ slots) (x) (hx : x ∈ slice C A i) : ∃ c : K, x = c • H i := by
    have sz : finrank K (slice C A i) = 1 := by
      rw [← fr_slot C ia i]
      exact (Finset.mem_filter.mp hi).2
    have incl : Submodule.span K {H i} ≤ slice C A i :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (ha i)
    have eq' := Submodule.eq_of_le_of_finrank_eq incl
      ((finrank_span_singleton (h0 i)).trans sz.symm)
    rw [← eq'] at hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c,hc.symm⟩
  obtain ⟨e,lines,p,hp,extra⟩ := frameChoiceClaim hk dim H fs slots many
  let L := slice C A
  let P := trivialChanges C A H
  let z : (V →ₗ[K] V) × (∀ i, L i) :=
    (LinearMap.id,fun i => ⟨-H i,Submodule.neg_mem _ (show H i ∈ L i from ha i)⟩)
  have nz : z ≠ 0 := by
    intro hz
    apply h0 p
    exact congrArg (fun t : (V →ₗ[K] V) × (∀ i, L i) => t.1 (H p)) hz
  have kn : ker P = Submodule.span K {z} := by
    apply le_antisymm
    · rintro ⟨X,l⟩ h
      have t (i) : (l i).val = -X (H i) := eq_neg_of_add_eq_zero_right (congrFun (mem_ker.mp h) i)
      have good (i) : X (H i) ∈ L i := by
        have k := (l i).property
        rw [t] at k
        exact (Submodule.neg_mem_iff _).mp k
      obtain ⟨c,hc⟩ := line p hp _ (good p)
      have diag (j) : ∃ u : K, X (e j) = u • e j := by
        obtain ⟨i,his,hi⟩ := lines j
        rw [← hi]
        exact line i his _ (good i)
      choose u hu using diag
      have xe : c • (LinearMap.id : V →ₗ[K] V) = X := by
        apply e.ext
        intro j
        have h := congrArg (e.coord j) hc
        conv_lhs at h => rw [← e.sum_repr (H p)]
        simp only [map_sum, map_smul, hu, Basis.coord_apply, Basis.repr_self_apply, smul_eq_mul] at h
        simp [mul_ite] at h
        have uc : u j = c := by
          apply mul_left_cancel₀ (extra j)
          exact h.trans (mul_comm _ _)
        rw [hu,uc]
        rfl
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c,Prod.ext xe ?_⟩
      funext i
      apply Subtype.ext
      change c • (-H i) = (l i).val
      rw [t,← xe,smul_neg]
      rfl
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = z)
      apply mem_ker.mpr
      funext i
      exact add_neg_cancel (H i)

  have enddim : finrank K (V →ₗ[K] V) = k*k := by
    have h := (e.constr (M' := V) K).finrank_eq
    rw [← h,finrank_pi_fintype]
    simp [dim]
  have big : finrank K (Fin (2*k) → V) = k*k + k*k := by
    rw [finrank_pi_fintype]
    simp [dim,two_mul,add_mul]
  have h := Ω.finrank_range_add_finrank_ker
  rw [eq,big] at h
  have r := P.finrank_range_add_finrank_ker
  rw [kn,finrank_span_singleton nz,finrank_prod,enddim,finrank_pi_fintype] at r
  simp_rw [fr_slot C ia]
  unfold P at r
  omega

theorem frameExclusionClaim : FrameExclusionClaim := by
  classical
  intro K V E W _ _ _ _ _ _ _ _ _ _ _ _ dim dE C H J A B b mx fs orth sp null ha hb ia ib
  let d := slotDim21 (k := 4) C A
  have nz (i : Fin 8) : 1 ≤ d i := by
    have h0 := fr_nonzero (k := 4) (by decide) fs i
    have hn : A (H i) ≠ 0 := fun e => h0 (ia (e.trans (map_zero _).symm))
    apply Submodule.one_le_finrank_iff.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨A (H i),⟨⟨_,rfl⟩,mem_ker.mpr (ha i)⟩,hn⟩
  have bound : (∑ _i : Fin 8, (2 : ℕ)) ≤ ∑ i, (d i + if d i = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have n := nz i
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole] at bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id] at bound
  change (∑ i, d i) ≠ 8 ∧ (∑ i, d i) ≠ 10
  by_cases lt : ∑ i, d i ≤ 10
  · have enough : 4+1 ≤ #{i | d i = 1} := by omega
    obtain ⟨Ω,_,_,⟨a,ev⟩,rank⟩ := frameRankClaim (k:=4) (by decide) dim dE C H J A B b
      mx fs orth sp null ha hb ia ib enough
    change finrank K (range Ω) + (∑ i, d i) = 4*4+1 at rank
    omega
  omega

end F21
