import Base24
open Module LinearMap F21 F22 F23
noncomputable section
namespace F24

/-- Every full-support relation on a nonempty sublist is prohibited
by the two span dimensions. This criterion is sufficient. -/
def LineRankClaim : Prop :=
  ∀ {I X Y : Type} [Fintype I] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (x : I → X) (y : I → Y) (s : Finset I),
    (∀ t : Finset I, t ⊆ s → t.Nonempty →
      t.card < finrank ℝ (Submodule.span ℝ (x '' (t : Set I))) +
        finrank ℝ (Submodule.span ℝ (y '' (t : Set I)))) →
    s.card ≤ finrank ℝ (range (pairedEval24 x y))

/-- Four-space tangent bound for an arbitrary list of pairs from the
full slices. The label map may repeat slots or omit them. -/
def SlotBoundClaim : Prop :=
  ∀ {I J W : Type} [Fintype J] [AddCommGroup W] [Module ℝ W]
    (C : I → Space23 →ₗ[ℝ] W) (S T : Submodule ℝ Space23) (b : Pair23),
    finrank ℝ S = 4 → finrank ℝ T = 4 →
    (∀ x ∈ S, ∀ y ∈ T, b x y = 0) →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ (a : J → I) (x : J → S) (y : J → T),
    (∀ j, C (a j) (x j).val = 0) → (∀ j, C (a j) (y j).val = 0) →
    finrank ℝ (tangent22 C S) + finrank ℝ (range (pairedEval24 x y)) ≤ 16

end F24
