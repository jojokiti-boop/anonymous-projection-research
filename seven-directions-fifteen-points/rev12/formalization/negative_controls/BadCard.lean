import FanoOrdinaryPadding
example (a b : Fin 7 → ℝ) :
    ∃ U V : Finset Fano.Pt, U.card = 14 ∧ V.card = 14 ∧ U ≠ V ∧
      ∀ i : Fin 7, U.val.map (fun p => a i * p.1 + b i * p.2) =
                   V.val.map (fun p => a i * p.1 + b i * p.2) :=
  Fano.all_rows_finset a b
