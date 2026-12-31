import Grass23
open Module LinearMap F22
open scoped Classical
noncomputable section
namespace F23

theorem exactClaim : ExactClaim := by
  intro K F E W I _ _ _ _ _ C S T ht J _ p b hp
  let L := coordinates23 (K := K) S b
  let u (j : J) := b.symm (Pi.single j 1)
  have eq (d : Derivation K F F) : T d = 0 ↔ ∀ x : L, d (x : F) = 0 := by
    constructor
    · intro h x
      refine IntermediateField.adjoin_induction K (p := fun z _ => d z = 0)
        ?_ d.map_algebraMap ?_ ?_ ?_ x.property
      · rintro _ ⟨⟨j,e⟩,rfl⟩
        let y : E → F := fun i => d ((u j).val i)
        have hy : y ∈ S := (quotientZero23 S y).mp (by
          change S.mkQ (fun i => d ((u j).val i)) = 0
          rw [← ht, h]; rfl)
        have hz : (⟨y,hy⟩ : S) = 0 := by
          apply b.injective
          rw [map_zero]
          funext l
          rw [hp]
          change d ((u j).val (p l)) = 0
          rw [← hp, show b (u j) = Pi.single j 1 from b.apply_symm_apply _]
          by_cases hlj : l = j <;> simp [Pi.single_apply, hlj]
        exact congrFun (congrArg Subtype.val hz) e
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro a _ ha
        rw [d.leibniz_inv, ha, smul_zero]
      · intro a b _ _ ha hb
        rw [d.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · intro h
      have hu (j : J) : (T d).val (u j) = 0 := by
        rw [ht]
        have hn : (fun e => d ((u j).val e)) = 0 := by
          funext e
          exact h ⟨_, IntermediateField.subset_adjoin K _ (Set.mem_range_self (j,e))⟩
        rw [hn, map_zero]
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      change (T d).val x = 0
      have ex : x = b.symm (∑ j, b x j • (Pi.single j 1 : J → F)) := by
        rw [sum23, b.symm_apply_apply]
      rw [ex, map_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, map_smul, hu j, smul_zero]
  exact ⟨eq, le_antisymm (fieldClaim L T fun d => (eq d).mp)
    (rankClaim L T fun d => (eq d).mpr)⟩

theorem grassClaim : GrassClaim := by
  intro K F E W I _ _ _ _ _ C c S J _ p b hp
  obtain ⟨T, ht⟩ := actionClaim C c S
  rw [(exactClaim C S T ht p b hp).2, Nat.cast_le]
  exact Submodule.finrank_le _
end F23
