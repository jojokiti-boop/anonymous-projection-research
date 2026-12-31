import Line24Target
import LineRank24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

variable {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

private theorem spread (H : Arr23 k) (fs : fullSpark21 (K := ℝ) k H)
    (A : RMap (Fin k) Slots23) (rank : finrank ℝ (range A) = 4)
    (p : Finset (Fin (2*k))) :
    min k p.card + 4 ≤ finrank ℝ (Submodule.span ℝ
      ((fun i => A.rangeRestrict (H i)) '' (p : Set _))) + k := by
  let U := Submodule.span ℝ ((fun i => A.rangeRestrict (H i)) '' (p : Set _))
  obtain ⟨s,sub,cs⟩ := Finset.exists_subset_card_eq (min_le_right k p.card)
  let P := Submodule.span ℝ (Set.range (fun i : s => H i.val))
  have large : min k p.card ≤ finrank ℝ P := by
    have h := linearIndependent_iff_card_le_finrank_span.mp
      (fs s (cs.le.trans (min_le_left _ _)))
    rw [Fintype.card_coe,cs] at h
    exact h
  let B := A.rangeRestrict.comp P.subtype
  have ub : range B ≤ U := by
    have le : P ≤ U.comap A.rangeRestrict := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      exact Submodule.subset_span ⟨i.val,sub i.property,rfl⟩
    rintro _ ⟨v,rfl⟩
    exact le v.property
  have kb : (ker B).map P.subtype ≤ ker A := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hv))
  have dk := Submodule.finrank_mono kb
  rw [Submodule.finrank_map_subtype_eq] at dk
  have dr := Submodule.finrank_mono ub
  have rk := A.finrank_range_add_finrank_ker
  rw [rank,finrank_pi,Fintype.card_fin] at rk
  have balance := B.finrank_range_add_finrank_ker
  change min k p.card + 4 ≤ finrank ℝ U + k
  omega

private theorem few (x : Fin (2*k) → X)
    (h : ∀ p : Finset (Fin (2*k)), min k p.card + 4 ≤
      finrank ℝ (Submodule.span ℝ (x '' (p : Set _))) + k)
    (u : Submodule ℝ X) (du : finrank ℝ u ≤ 1)
    (p : Finset (Fin (2*k))) (hp : ∀ i ∈ p, x i ∈ u) :
    p.card + 4 ≤ finrank ℝ u + k := by
  have sub : Submodule.span ℝ (x '' (p : Set _)) ≤ u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hp i hi
  have := Submodule.finrank_mono sub
  specialize h p
  omega

private theorem zeros (x : Fin (2*k) → X)
    (h : ∀ p : Finset (Fin (2*k)), min k p.card + 4 ≤
      finrank ℝ (Submodule.span ℝ (x '' (p : Set _))) + k) :
    (Finset.univ.filter (fun i => x i = 0)).card + 4 ≤ k := by
  simpa using few x h ⊥ (by simp) (Finset.univ.filter (fun i => x i = 0))
    (by intro i hi; exact (Finset.mem_filter.mp hi).2)

private theorem separated (hk : k = 5) (x : Fin (2*k) → X)
    (h : ∀ p : Finset (Fin (2*k)), min k p.card + 4 ≤
      finrank ℝ (Submodule.span ℝ (x '' (p : Set _))) + k)
    (bad : Finset (Fin (2*k))) (b : bad.card + 4 ≤ k) :
    ∃ s : Finset (Fin (2*k)), s.card = 5 ∧ (∀ i ∈ s, x i ≠ 0 ∧ i ∉ bad) ∧
    Set.InjOn (fun i => Submodule.span ℝ ({x i} : Set X)) s := by
  let z := Finset.univ.filter (fun i => x i = 0)
  let g := (z ∪ bad)ᶜ
  let f := fun i => Submodule.span ℝ ({x i} : Set X)
  have low : 10 ≤ g.card + z.card + bad.card := by
    have a : g.card = 2*k - (z ∪ bad).card := by rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_union_le z bad
    omega
  have zero : z.card + 4 ≤ k := zeros x h
  have nz (i) (hi : i ∈ g) : x i ≠ 0 ∧ i ∉ bad := by simpa [g,z] using hi
  have bound := Finset.card_le_mul_card_image (f := f) g (2-z.card) (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have d : finrank ℝ (f i) = 1 := finrank_span_singleton (nz i hi).1
    let t := g.filter (fun j => f j = f i)
    have ub := few x h (f i) d.le (t ∪ z) (by
      intro j hj
      rcases Finset.mem_union.mp hj with hj|hj
      · rw [← (Finset.mem_filter.mp hj).2]
        exact Submodule.subset_span rfl
      rw [(Finset.mem_filter.mp hj).2]
      exact Submodule.zero_mem _)
    have dis : Disjoint t z := Finset.disjoint_left.mpr (by
      intro j hj hz
      exact (nz j (Finset.mem_filter.mp hj).1).1 (Finset.mem_filter.mp hz).2)
    rw [Finset.card_union_of_disjoint dis] at ub
    change t.card ≤ _
    omega)
  have five : 5 ≤ (g.image f).card := by
    have zz : z.card = 0 ∨ z.card = 1 := by omega
    rcases zz with zz|zz <;> rw [zz] at bound <;> omega
  obtain ⟨s,sub,inj,e⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (g : Set _) (g.image f)
    (f := f) (by rw [Finset.coe_image]; exact Set.surjOn_image ..)
  rw [← e,Finset.card_image_iff.mpr inj] at five
  obtain ⟨t,ts,ct⟩ := Finset.exists_subset_card_eq five
  exact ⟨t,ct,fun i hi => nz i (sub (ts hi)),inj.mono (Finset.coe_subset.mpr ts)⟩

private theorem tiny {I : Type} (x : I → X) (t : Finset I)
    (h : ∀ i ∈ t, x i ≠ 0) (p : t.Nonempty) :
    0 < finrank ℝ (Submodule.span ℝ (x '' (t : Set I))) := by
  obtain ⟨i,hi⟩ := p
  apply (finrank_pos_iff (R := ℝ)).mpr
  apply Submodule.nontrivial_iff_ne_bot.mpr
  exact (Submodule.ne_bot_iff _).mpr ⟨x i,Submodule.subset_span ⟨i,hi,rfl⟩,h i hi⟩

set_option maxHeartbeats 1000000 in
theorem shortRankClaim : ShortRankClaim := by
  intro k hk lim H J hp jp A B da db R
  let x := fun i => A.rangeRestrict (H i)
  let y := fun i => B.rangeRestrict (J i)
  have hx := spread H hp A da
  have hy := spread J jp B db
  have goal : 15-2*k ≤ R := by
    change _ ≤ finrank ℝ (range (pairedEval24 x y))
    by_cases four : k = 4
    · obtain ⟨s,_,card⟩ := Finset.exists_subset_card_eq
        (show 7 ≤ (Finset.univ : Finset (Fin (2*k))).card by simp [four])
      apply le_trans (show 15-2*k ≤ s.card by omega)
      apply lineRankClaim
      intro t sub ne
      have := Finset.card_le_card sub
      have p := Finset.card_pos.mpr ne
      have a := hx t
      have b := hy t
      unfold x y
      omega
    obtain ⟨s,card,good,inj⟩ := separated (by omega) x hx _ (zeros y hy)
    apply le_trans (show 15-2*k ≤ s.card by omega)
    apply lineRankClaim
    intro t sub ne
    have tx := tiny x t (fun i hi => (good i (sub hi)).1) ne
    have ty := tiny y t (fun i hi h =>
      (good i (sub hi)).2 (by simp [h])) ne
    have a := hx t
    have b := hy t
    have le := Finset.card_le_card sub
    let X := Submodule.span ℝ (x '' (t : Set _))
    let Y := Submodule.span ℝ (y '' (t : Set _))
    change min k t.card + 4 ≤ finrank ℝ X + k at a
    change min k t.card + 4 ≤ finrank ℝ Y + k at b
    change 0 < finrank ℝ X at tx
    change 0 < finrank ℝ Y at ty
    change t.card < finrank ℝ X + finrank ℝ Y
    by_contra fail
    have d : finrank ℝ X = 1 := by omega
    have eq (i) (hi : i ∈ t) : Submodule.span ℝ ({x i} : Set (range A)) = X := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i,hi,rfl⟩)
      rw [finrank_span_singleton (good i (sub hi)).1,d]
    have one : t.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      exact inj (sub hi) (sub hj) ((eq i hi).trans (eq j hj).symm))
    omega
  omega

end F24
