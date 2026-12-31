import PairPlane25Target
open Module LinearMap F24
open scoped Classical
noncomputable section
namespace F25

variable {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  {x : Fin (2*k) → X} {y : Fin (2*k) → Y}
  {L : Fin (2*k) → Submodule ℝ X} {M : Fin (2*k) → Submodule ℝ Y}
  {q : X ≃ₗ[ℝ] Dual ℝ X} {t : Y ≃ₗ[ℝ] Dual ℝ Y}
  {D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)}

private theorem hyperplane25 (sx : Side25 k x L q) (f : Dual ℝ X) (nf : f ≠ 0) :
    (Finset.univ.filter (fun i => x i ∈ ker f)).card < k := by
  have d := Submodule.finrank_lt (show ker f ≠ ⊤ from fun e => nf (ker_eq_top.mp e))
  rw [sx.dim] at d
  have := sx.few (ker f) d
  omega

/-- A fixed nonzero covector of X/U tensored with the dual of Y
already gives four independent values. -/
theorem projFour25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (U : Submodule ℝ X) (du : finrank ℝ U < 4) :
    4 ≤ finrank ℝ (range (pairedEval24 (U.mkQ ∘ x) y)) := by
  have eu := U.finrank_quotient_add_finrank
  rw [sx.dim] at eu
  haveI : Nontrivial (Dual ℝ (X ⧸ U)) := (finrank_pos_iff (R := ℝ)).mp (by
    rw [Subspace.dual_finrank_eq]; omega)
  obtain ⟨f,hf⟩ := exists_ne (0 : Dual ℝ (X ⧸ U))
  have nf : f.comp U.mkQ ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro a
    obtain ⟨b,rfl⟩ := U.mkQ_surjective a
    exact LinearMap.ext_iff.mp he b
  let E := pairedEval24 (U.mkQ ∘ x) y
  let B : Dual ℝ Y →ₗ[ℝ] range E :=
    E.rangeRestrict.comp (LinearMap.smulRightₗ f)
  have inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro g eq
    by_contra ng
    let p := Finset.univ.filter (fun i => x i ∈ ker (f.comp U.mkQ))
    let r := Finset.univ.filter (fun i => y i ∈ ker g)
    have cover : (Finset.univ : Finset (Fin (2*k))) ⊆ p ∪ r := by
      intro i hi
      have mul : f (U.mkQ (x i)) * g (y i) = 0 := congrFun (congrArg Subtype.val eq) i
      rcases mul_eq_zero.mp mul with h|h
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hi,mem_ker.mpr h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi,mem_ker.mpr h⟩))
    have h := (Finset.card_le_card cover).trans (Finset.card_union_le p r)
    rw [Finset.card_univ,Fintype.card_fin] at h
    have hp : p.card < k := hyperplane25 sx _ nf
    have hr : r.card < k := hyperplane25 sy _ ng
    omega
  have bound := (range B).finrank_le
  rw [finrank_range_of_inj inj, Subspace.dual_finrank_eq, sy.dim] at bound
  exact bound

private theorem spanQuotient25 (sx : Side25 k x L q) (U : Submodule ℝ X)
    (p s : Finset (Fin (2*k))) (hp : ∀ i ∈ p, x i ∈ U)
    (hs : k ≤ (p ∪ s).card) :
    Submodule.span ℝ ((U.mkQ ∘ x) '' (s : Set _)) = ⊤ := by
  let Z := Submodule.span ℝ ((U.mkQ ∘ x) '' (s : Set _))
  have le : Submodule.span ℝ (x '' (↑(p ∪ s) : Set _)) ≤ Z.comap U.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply Submodule.mem_comap.mpr
    rcases Finset.mem_union.mp hi with h|h
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (hp i h)]
      exact Z.zero_mem
    exact Submodule.subset_span ⟨i,h,rfl⟩
  have lb := sx.spread (p ∪ s)
  rw [min_eq_left hs] at lb
  have ub := (Submodule.span ℝ (x '' (↑(p ∪ s) : Set _))).finrank_le
  rw [sx.dim] at ub
  have top := Submodule.eq_top_of_finrank_eq (ub.antisymm (by omega) |>.trans sx.dim.symm)
  rw [top] at le
  apply top_unique
  intro v _
  obtain ⟨z,rfl⟩ := U.mkQ_surjective v
  exact le (Submodule.mem_top (x := z))

private theorem positive25 {I : Type} (x : I → X) (s : Finset I)
    (hs : s.Nonempty) (nz : ∀ i ∈ s, x i ≠ 0) :
    0 < finrank ℝ (Submodule.span ℝ (x '' (s : Set _))) := by
  obtain ⟨i,hi⟩ := hs
  apply (finrank_pos_iff (R := ℝ)).mpr
  apply Submodule.nontrivial_iff_ne_bot.mpr
  exact (Submodule.ne_bot_iff _).mpr ⟨x i,Submodule.subset_span ⟨i,hi,rfl⟩,nz i hi⟩

set_option maxHeartbeats 800000 in
/-- Five independent projected products in the two boundary cases.
For k=5, three labels over U suffice, including repetitions. -/
theorem projFive25 (hk : 4 ≤ k) (sk : k ≤ 5) (sx : Side25 k x L q)
    (sy : Side25 k y M t) (link : Link25 k x y L M D)
    (u : Fin (2*k)) (du : finrank ℝ (L u) = 2)
    (enough : k = 5 → 3 ≤ (Finset.univ.filter (fun i => x i ∈ L u)).card) :
    5 ≤ finrank ℝ (range (pairedEval24 ((L u).mkQ ∘ x) y)) := by
  let p := Finset.univ.filter (fun i => x i ∈ L u)
  have hp : p.card + 4 ≤ 2 + k := (sx.few (L u) (by omega)).trans (by rw [du])
  have sz : 5 ≤ pᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨s,hs,cs⟩ := Finset.exists_subset_card_eq sz
  refine cs.ge.trans (lineRankClaim _ _ s ?_)
  intro r rs nz
  have off (i) (hi : i ∈ r) : x i ∉ L u :=
    fun h => Finset.mem_compl.mp (hs (rs hi)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have px := positive25 ((L u).mkQ ∘ x) r nz (by
    intro i hi h
    exact off i hi ((Submodule.Quotient.mk_eq_zero (L u)).mp h))
  have py := positive25 y r nz (by
    intro i hi h
    apply off i hi
    apply (link.test u i).mpr
    rw [h]
    exact (M u).zero_mem)
  have lb := sy.spread r
  have size := Finset.card_le_card rs
  by_cases big : k ≤ p.card + r.card
  · have dis : Disjoint p r := Finset.disjoint_left.mpr (by
      intro i hi ri; exact off i ri (Finset.mem_filter.mp hi).2)
    have span := spanQuotient25 sx (L u) p r (fun _ hi => (Finset.mem_filter.mp hi).2)
      (by rw [Finset.card_union_of_disjoint dis]; exact big)
    rw [span,finrank_top]
    have d := (L u).finrank_quotient_add_finrank
    rw [sx.dim] at d
    omega
  · change k = 5 → 3 ≤ p.card at enough
    omega

end F25
