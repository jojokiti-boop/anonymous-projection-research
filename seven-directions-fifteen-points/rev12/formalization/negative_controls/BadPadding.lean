import FanoOrdinaryPadding
example (a b : Fin 7 → ℝ) (r : ℕ) :
    ∃ U V : Finset Fano.Pt, U.card = 15+r+1 ∧ V.card = 15+r ∧ U ≠ V ∧
      ∀ i : Fin 7, U.val.map (fun p => a i * p.1 + b i * p.2) =
                   V.val.map (fun p => a i * p.1 + b i * p.2) :=
  Fano.padded_finset a b r
