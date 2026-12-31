import Rows25Target
open Module MvPolynomial
noncomputable section
namespace F25

private theorem entry25 {K I : Type} [Field K] (c : K) (h : K ⊕ I) (x : I) :
    let P : MvPolynomial I K := C c * Sum.elim C X h
    P.degreeOf x ≤ 1 ∧ (h ≠ .inr x → P.degreeOf x = 0) := by
  classical
  cases h with
  | inl a =>
    change (C c * (C a : MvPolynomial I K)).degreeOf x ≤ 1 ∧
      (_ → (C c * (C a : MvPolynomial I K)).degreeOf x = 0)
    rw [← map_mul, degreeOf_C]
    simp
  | inr y =>
    have le := degreeOf_C_mul_le (X y) x c
    rw [degreeOf_X] at le
    refine ⟨le.trans ?_, fun ne => ?_⟩
    · split <;> decide
    · have xy : x ≠ y := fun e => ne (congrArg Sum.inr e.symm)
      rw [if_neg xy] at le
      exact Nat.eq_zero_of_le_zero le

theorem rowsClaim : RowsClaim := by
  classical
  intro k K I J _ _ c h loc row col M
  constructor
  · intro x i j
    exact (entry25 (c (row i).1 (row i).2 (col j).1) (h (row i).1 (col j).2) x).1
  intro x
  let s := Finset.univ.filter (fun i : J => ∃ j, h (row i).1 j = .inr x)
  have inj : Function.Injective (fun i : s => (row i.val).2) := by
    intro i i' same
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp i.property).2
    obtain ⟨j',hj'⟩ := (Finset.mem_filter.mp i'.property).2
    exact Subtype.ext (row.injective (Prod.ext (loc x _ j _ j' hj hj') same))
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_fin] at bound
  refine ⟨s,bound,?_⟩
  intro i off j
  apply (entry25 (c (row i).1 (row i).2 (col j).1) (h (row i).1 (col j).2) x).2
  exact fun e => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(col j).2,e⟩)

private theorem innerIndex25 {K : Type} [Field K] {k : ℕ}
    (x : Inner25 k × Inner25 k) (i : Fin k ⊕ Fin k) (j : Fin k)
    (h : innerSlots25 K k i j = .inr x) : i = .inr x.1.val := by
  cases i with
  | inl i => simp [innerSlots25] at h
  | inr i =>
    rw [innerSlots25] at h
    split at h
    · cases Sum.inr.inj h
      rfl
    · contradiction

theorem rowChartsClaim : RowChartsClaim := by
  intro K _ k
  constructor
  · intro x i j i' j' h h'
    cases i with
    | inl a => simp [fullSlots25] at h
    | inr a =>
      cases i' with
      | inl b => simp [fullSlots25] at h'
      | inr b =>
        have same : (a,j) = (b,j') := Sum.inr.inj (h.trans h'.symm)
        exact congrArg Sum.inr (congrArg Prod.fst same)
  · intro x i j i' j' h h'
    exact (innerIndex25 x i j h).trans (innerIndex25 x i' j' h').symm

end F25
