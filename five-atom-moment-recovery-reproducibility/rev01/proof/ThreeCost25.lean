import ThreeCost25Target
import LineRank24
open Module LinearMap F24
noncomputable section
namespace F25

private theorem twoMarks {I X : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (x : I → X) (nz : ∀ i, x i ≠ 0)
    (distinct : ∀ i j, ∀ c : ℝ, x i = c • x j → i = j) (s : Finset I)
    (ne : s.Nonempty) : min 2 s.card ≤ finrank ℝ (Submodule.span ℝ (x '' (s : Set I))) := by
  by_cases h : 1 < s.card
  · obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp h
    have lin : LinearIndependent ℝ ![x i, x j] :=
      linearIndependent_fin2.mpr ⟨nz j,fun c e => ij (distinct i j c e.symm)⟩
    have rank := finrank_span_eq_card lin
    rw [Fintype.card_fin] at rank
    refine (min_le_left 2 s.card).trans (rank.ge.trans (Submodule.finrank_mono ?_))
    apply Submodule.span_mono
    rintro _ ⟨u,rfl⟩
    fin_cases u
    · exact ⟨i,hi,rfl⟩
    · exact ⟨j,hj,rfl⟩
  · obtain ⟨i,hi⟩ := ne
    have rank := finrank_span_singleton (K := ℝ) (nz i)
    refine (show min 2 s.card ≤ 1 from by omega).trans
      (rank.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_)))
    exact Set.singleton_subset_iff.mpr ⟨i,hi,rfl⟩

theorem threeCostClaim : ThreeCostClaim := by
  intro I D X Y _ _ _ _ _ _ _ _ _ h x y nx ny dx dy f vanish
  have low : Fintype.card I ≤ finrank ℝ (range (pairedEval24 x y)) := by
    rw [← Finset.card_univ]
    apply lineRankClaim x y
    intro s _ ne
    have a := twoMarks x nx dx s ne
    have b := twoMarks y ny dy s ne
    have c := Finset.card_le_univ s
    have pos := Finset.card_pos.mpr ne
    omega
  have incl : range f ≤ ker (pairedEval24 x y) := by
    rintro _ ⟨d,rfl⟩
    exact mem_ker.mpr (funext (vanish d))
  have count := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := X →ₗ[ℝ] Module.Dual ℝ Y) (V₂ := I → ℝ) (pairedEval24 x y)
  rw [finrank_linearMap, Subspace.dual_finrank_eq] at count
  rw [Nat.add_comm]
  exact (Nat.add_le_add low (Submodule.finrank_mono incl)).trans count.le

end F25
