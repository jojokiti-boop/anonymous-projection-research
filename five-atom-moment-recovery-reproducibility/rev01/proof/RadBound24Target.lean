import Base24
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

/-- Image dimension bound in the (4,3) branch. P and Q are the two
ternary quotient maps. The unconditional part applies even when there
are no plane slots. At the selected slots the quotient kernels belong
to their respective slices. No independence of marks is assumed here. -/
def RadBoundClaim : Prop :=
  ∀ {I W X Y : Type} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (C : I → Space23 →ₗ[ℝ] W) (S T : Submodule ℝ Space23) (b : Pair23),
    finrank ℝ S = 4 → finrank ℝ T = 4 →
    (∀ x ∈ S, ∀ y ∈ T, b x y = 0) →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ (P : S →ₗ[ℝ] X) (Q : T →ₗ[ℝ] Y),
    Function.Surjective P → Function.Surjective Q → finrank ℝ X = 3 → finrank ℝ Y = 3 →
    ∀ (x : I → S) (y : I → T),
    (∀ i, C i (x i).val = 0) → (∀ i, C i (y i).val = 0) →
    let L := fun i => (ker (C i)).comap S.subtype
    let M := fun i => (ker (C i)).comap T.subtype
    let D := finrank ℝ (tangent22 C S)
    let R := finrank ℝ (range (pairedEval24 (P ∘ x) (Q ∘ y)))
    D + R ≤ 16 ∧
    ∀ p : Finset I, (∀ i ∈ p, ker P ≤ L i) → (∀ i ∈ p, ker Q ≤ M i) →
      D + R + finrank ℝ (⨆ i ∈ p, L i : Submodule ℝ S) + finrank ℝ (⨆ i ∈ p, M i : Submodule ℝ T) ≤ 17

end F24
