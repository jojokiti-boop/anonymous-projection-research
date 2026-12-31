import Flag25Target
open Module LinearMap F24
open scoped Classical
noncomputable section
namespace F25

private theorem pre25 {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (p : V →ₗ[K] W) (hp : Function.Surjective p)
    (f : Dual K W) (nf : f ≠ 0) : f.comp p ≠ 0 := by
  intro he
  apply nf
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := hp z
  exact LinearMap.congr_fun he v

set_option maxHeartbeats 600000 in
private theorem step25 {K I Y : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (y : I → Y) (dy : 0 < finrank K Y) (n : ℕ) :
    ∀ {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X],
    0 < finrank K X → finrank K X ≤ n → ∀ x : I → X, uncover25 K x y →
      finrank K X + finrank K Y ≤ finrank K (range (prodEval25 K x y)) + 1 := by
  induction n with
  | zero => intro X _ _ _ dx e; omega
  | succ n ih =>
    intro X _ _ _ dx e x cover
    haveI : Nontrivial (Dual K X) := (finrank_pos_iff (R := K)).mp
      (by rw [Subspace.dual_finrank_eq]; exact dx)
    obtain ⟨f,hf⟩ := exists_ne (0 : Dual K X)
    let E := prodEval25 K x y
    by_cases base : finrank K X = 1
    · let B : Dual K Y →ₗ[K] range E :=
        E.rangeRestrict.comp (LinearMap.smulRightₗ f)
      have inj : Function.Injective B := by
        rw [injective_iff_map_eq_zero]
        intro g eq
        by_contra ng
        obtain ⟨i,ni⟩ := cover f hf g ng
        exact ni (congrFun (congrArg Subtype.val eq) i)
      have r := (range B).finrank_le
      rw [finrank_range_of_inj inj,Subspace.dual_finrank_eq] at r
      change finrank K X + finrank K Y ≤ finrank K (range E) + 1
      omega
    haveI : Nontrivial (Dual K Y) := (finrank_pos_iff (R := K)).mp
      (by rw [Subspace.dual_finrank_eq]; exact dy)
    obtain ⟨g,hg⟩ := exists_ne (0 : Dual K Y)
    obtain ⟨i,hi⟩ := cover f hf g hg
    have zi : x i ≠ 0 := fun h => hi (by rw [h,map_zero,zero_mul])
    let U := Submodule.span K ({x i} : Set X)
    let z := U.mkQ ∘ x
    have card := U.finrank_quotient_add_finrank
    have one : finrank K U = 1 := finrank_span_singleton zi
    have sub : uncover25 K z y := by
      intro a ha b hb
      exact cover _ (pre25 _ U.mkQ_surjective a ha) b hb
    have bound := ih (X := X ⧸ U) (by omega) (by omega) z sub
    have lt : range (prodEval25 K z y) < range E := by
      refine lt_of_le_not_ge ?_ ?_
      · rintro _ ⟨B,rfl⟩
        exact ⟨B.comp U.mkQ,rfl⟩
      intro le
      obtain ⟨B,hB⟩ := le (mem_range_self E (f.smulRight g))
      have h : B (z i) (y i) = f (x i) * g (y i) := congrFun hB i
      have zero : z i = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Set.mem_singleton _))
      exact hi (h.symm.trans (by rw [zero,map_zero,zero_apply]))
    have r := Submodule.finrank_lt_finrank_of_lt lt
    change finrank K X + finrank K Y ≤ finrank K (range E) + 1
    omega

theorem flagClaim : FlagClaim := by
  intro K I X Y _ _ _ _ _ _ _ dx dy x y cover
  exact step25 y dy _ dx le_rfl x cover

theorem projectClaim : ProjectClaim := by
  intro k X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ x y L M q t sx sy p s hp hs dz dw
  apply flagClaim (K := ℝ) dz dw (p ∘ x) (s ∘ y)
  intro f nf g ng
  have fx := pre25 p hp f nf
  have gy := pre25 s hs g ng
  have dx := Submodule.finrank_lt (show ker (f.comp p) ≠ ⊤ from fun e => fx (ker_eq_top.mp e))
  have dy := Submodule.finrank_lt (show ker (g.comp s) ≠ ⊤ from fun e => gy (ker_eq_top.mp e))
  rw [sx.dim] at dx
  rw [sy.dim] at dy
  have cx := sx.few _ dx
  have cy := sy.few _ dy
  by_contra! bad
  let a := Finset.univ.filter (fun i => x i ∈ ker (f.comp p))
  let b := Finset.univ.filter (fun i => y i ∈ ker (g.comp s))
  have both : (Finset.univ : Finset (Fin (2*k))) ⊆ a ∪ b := by
    intro i hi
    rcases mul_eq_zero.mp (bad i) with e|e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,mem_ker.mpr e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,mem_ker.mpr e⟩)
  have h := (Finset.card_le_card both).trans (Finset.card_union_le a b)
  rw [Finset.card_univ,Fintype.card_fin] at h
  change a.card + 4 ≤ finrank ℝ (ker (f.comp p)) + k at cx
  change b.card + 4 ≤ finrank ℝ (ker (g.comp s)) + k at cy
  omega
end F25
