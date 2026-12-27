import LogarithmicBound
open Finset

theorem fixed_nonzero_directions (n d : ℕ) (hn : 0 < n) :
    ∃ u : Fin (Nat.clog 2 ((2*n)^(d+1))) → (Fin (d+1) → ℝ),
    (∀ a, u a ≠ 0) ∧
    ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card=n → Y.card=n →
      (∀ a, X.map (fun x => ∑ i, u a i * x i)=Y.map (fun x => ∑ i, u a i * x i)) → X=Y := by
  obtain ⟨t,_,_,h⟩ := Erasure.graded_log_count n d hn
  refine ⟨fun a i => (t a:ℝ)^i.val,?_,h⟩
  intro a z
  have zz := congrFun z (0 : Fin (d+1))
  simp at zz

#print axioms fixed_nonzero_directions
