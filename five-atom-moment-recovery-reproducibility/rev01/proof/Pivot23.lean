import Pivot23Target

open Module
namespace F23

/-- Restrict the ambient coordinate functionals to S. They separate points,
so a basis of the dual can be selected from them. Evaluation against that
basis gives the desired equivalence, even when the basis is empty. -/
theorem pivotClaim : PivotClaim := by
  classical
  intro F E _ _ S
  let row (i : E) : Dual F S := (LinearMap.proj i).comp S.subtype
  have hs : Submodule.span F (Set.range row) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have hn : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hn
    exact ⟨row i, Set.mem_range_self i, hi⟩
  obtain ⟨J, b, hb⟩ : ∃ (J : Type) (b : Basis J F (Dual F S)),
      Set.range b ⊆ Set.range row :=
    ⟨_, Basis.ofSpan hs.ge, Basis.ofSpan_subset hs.ge⟩
  letI : Fintype J := FiniteDimensional.fintypeBasisIndex b
  choose p hp using fun j => hb (Set.mem_range_self j)
  refine ⟨J, inferInstance, p, (Module.evalEquiv F S).trans b.dualBasis.equivFun, ?_⟩
  intro x j
  rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, ← hp j]
  rfl

end F23
