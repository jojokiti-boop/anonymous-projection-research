import Base25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

abbrev slice25 {E W : Type} (S : Submodule ℝ (E → ℝ)) (C : RMap E W) :=
  (ker C).comap S.subtype

/-- All comparisons hold before imposing the rank-four alternative. -/
def TransportClaim : Prop :=
  ∀ {k : ℕ} {E W : Type} [Fintype E] [Fintype W] (H J : Arr23 k)
    (C : Fin (2*k) → RMap E W), cuts22 C →
    ∀ (A B : RMap (Fin k) E), twin23 C H J A B →
    let L := fun i => slice25 (range A) (C i)
    let M := fun i => slice25 (range B) (C i)
    let x := A.rangeRestrict ∘ H
    let y := B.rangeRestrict ∘ J
    (∀ i j, finrank ℝ (L i ⊓ L j : Submodule ℝ (range A)) =
      finrank ℝ (M i ⊓ M j : Submodule ℝ (range B))) ∧
    (∀ a i, x i ∈ L a ↔ y i ∈ M a) ∧
    (∀ a i j, (∃ c : ℝ, x i - c • x j ∈ L a) ↔ (∃ c : ℝ, y i - c • y j ∈ M a))
end F25
