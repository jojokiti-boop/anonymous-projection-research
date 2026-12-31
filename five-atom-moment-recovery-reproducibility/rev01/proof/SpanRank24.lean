import SpanRank24Target
open Module LinearMap F21 F22 F23
noncomputable section
namespace F24

private theorem annihilate24 {k : ℕ} (hk : 4 ≤ k) (H : Arr23 k)
    (fs : fullSpark21 (K := ℝ) k H)
    {X : Type} [AddCommGroup X] [Module ℝ X]
    (P : (Fin k → ℝ) →ₗ[ℝ] X) (onto : Function.Surjective P)
    (f : Dual ℝ X) (s : Finset (Fin (2*k))) (hs : k ≤ s.card)
    (van : ∀ i ∈ s, f (P (H i)) = 0) : f = 0 := by
  obtain ⟨t,sub,ht⟩ := Finset.exists_subset_card_eq hs
  letI : Nonempty ↥t := (Finset.card_pos.mp (by omega : 0 < t.card)).to_subtype
  have top := (fs t ht.le).span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_coe, ht, finrank_pi, Fintype.card_fin])
  have incl : Submodule.span ℝ (Set.range (fun i : ↥t => H i)) ≤ ker (f.comp P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_ker.mpr (van i (sub i.property))
  rw [top] at incl
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := onto x
  exact mem_ker.mp (incl (Submodule.mem_top (x := v)))

-- One fixed nonzero functional on the second image suffices. Its zero
-- set contains fewer than k labels, so the complement spans on the left.
theorem spanRankClaim : SpanRankClaim := by
  classical
  intro k hk H J fh fj A B da db
  let x := fun i => A.rangeRestrict (H i)
  let y := fun i => B.rangeRestrict (J i)
  haveI : Nontrivial (Dual ℝ (range B)) := (Module.finrank_pos_iff (R := ℝ)).mp (by
    rw [Subspace.dual_finrank_eq,db]
    decide)
  obtain ⟨g,hg⟩ := exists_ne (0 : Dual ℝ (range B))
  let s := Finset.univ.filter (fun i => g (y i) = 0)
  have small : s.card < k := by
    by_contra! hs
    exact hg (annihilate24 hk J fj B.rangeRestrict B.surjective_rangeRestrict g s hs
      (fun _ h => (Finset.mem_filter.mp h).2))
  let E := pairedEval24 x y
  let L : Dual ℝ (range A) →ₗ[ℝ] range E :=
    E.rangeRestrict.comp (LinearMap.smulRightₗ.flip g)
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f eq
    apply annihilate24 hk H fh A.rangeRestrict A.surjective_rangeRestrict f sᶜ
      (by rw [Finset.card_compl,Fintype.card_fin]; omega)
    intro i hi
    have mul : f (x i) * g (y i) = 0 := congrFun (congrArg Subtype.val eq) i
    exact (mul_eq_zero.mp mul).resolve_right (fun h =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have bound := (range L).finrank_le
  rw [finrank_range_of_inj inj,Subspace.dual_finrank_eq,da] at bound
  exact bound

end F24
