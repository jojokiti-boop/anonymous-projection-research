import R3Proof

-- Independently stated here from the source question without the project's
-- definitions of Valid, Literal, Sharp or Separates.
theorem originalQuestion_exact_threshold (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {m : ℕ | ∃ d : Fin m → Fin k → ℝ,
      (∀ j, d j ≠ 0) ∧
      Function.Injective (fun X : {X : Multiset (Fin k → ℝ) // X.card = 3} =>
         fun j => X.val.map (fun x => ∑ i, d j i * x i))} (2*k) := by
  have H := Triple.statement hk
  have he : {m : ℕ | ∃ D : Fin m → Fin k → ℝ,
      (∀ j, ∃ i, D j i ≠ 0) ∧
      ∀ X Y : Multiset (Fin k → ℝ), X.card = 3 → Y.card = 3 →
      (∀ j, X.map (fun x => ∑ i, D j i * x i) =
        Y.map (fun y => ∑ i, D j i * y i)) → X = Y} =
    {m : ℕ | ∃ d : Fin m → Fin k → ℝ,
      (∀ j, d j ≠ 0) ∧
      Function.Injective (fun X : {X : Multiset (Fin k → ℝ) // X.card = 3} =>
        fun j => X.val.map (fun x => ∑ i, d j i * x i))} := by
    ext m
    constructor
    · rintro ⟨D, hn, hi⟩
      refine ⟨D, ?_, ?_⟩
      · intro j hz
        obtain ⟨i, h⟩ := hn j
        exact h (congrFun hz i)
      · intro X Y h
        apply Subtype.ext
        exact hi X.val Y.val X.property Y.property (fun j => congrFun h j)
    · rintro ⟨D, hn, hi⟩
      refine ⟨D, ?_, ?_⟩
      · intro j
        by_contra h
        push_neg at h
        apply hn j
        funext i
        exact h i
      · intro X Y hX hY h
        have E : (fun j => X.map (fun x => ∑ i, D j i * x i)) =
            (fun j => Y.map (fun y => ∑ i, D j i * y i)) := funext h
        have eq : (⟨X, hX⟩ : {X : Multiset (Fin k → ℝ) // X.card = 3}) = ⟨Y,hY⟩ := hi E
        exact congrArg Subtype.val eq
  simpa only [he] using H

#print axioms originalQuestion_exact_threshold
