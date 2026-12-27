import Logarithmic

open scoped BigOperators

/-- Direct restatement in the fixed-direction injectivity formulation. -/
theorem fixed_nonzero_directions (d n : ℕ) (hn : 0 < n) :
    ∃ D : Fin ((4*d+1) * (2*((2*n).log2+1))) → (Fin (d+1) → ℝ),
      (∀ a, D a ≠ 0) ∧
      Function.Injective (fun X : {X : Multiset (Fin (d+1) → ℝ) // X.card = n} =>
        fun a => X.1.map (fun x => ∑ i, D a i * x i)) := by
  obtain ⟨t, _, _, sep⟩ := Erasure.logarithmic d n hn
  refine ⟨fun a i => (t a : ℝ)^i.val, ?_, ?_⟩
  · intro a h
    have e := congrFun h (0 : Fin (d+1))
    simp at e
  · intro X Y h
    apply Subtype.ext
    exact sep X.1 Y.1 X.2 Y.2 (fun a => congrFun h a)

#print axioms fixed_nonzero_directions
