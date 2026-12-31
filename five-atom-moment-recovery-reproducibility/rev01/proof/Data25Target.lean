import Transfer25Target
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

/-- The abstract hypotheses on both sides, the bilinear tangent subspace,
and all symmetry bounds are consequences of the original twin data. -/
def DataClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ H J : Arr23 k, Function.Injective (atArray H) →
  ∀ C : Fin (2*k) → RMap Slots23 Labels, cuts22 C →
  ∀ b : Pair23, splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A B : RMap (Fin k) Slots23, twin23 C H J A B →
    finrank ℝ (range A) = 4 → finrank ℝ (range (pull23 b A)) = 4 →
    let L := fun i => slice25 (range A) (C i)
    let M := fun i => slice25 (range B) (C i)
    let x := A.rangeRestrict ∘ H
    let y := B.rangeRestrict ∘ J
    ∃ (q : range A ≃ₗ[ℝ] Dual ℝ (range A)) (t : range B ≃ₗ[ℝ] Dual ℝ (range B))
      (D : Submodule ℝ (range A →ₗ[ℝ] range B →ₗ[ℝ] ℝ)),
      Side25 k x L q ∧ Side25 k y M t ∧ Link25 k x y L M D ∧
      finrank ℝ D = finrank ℝ (tangent22 C (range A)) ∧
      ∀ P : Submodule ℝ (range A →ₗ[ℝ] range A),
        (∀ f ∈ P, ∀ a, q a a = 0 → q (f a) a = 0) →
        (∀ f ∈ P, ∀ i, finrank ℝ (L i) = 2 → ∀ a ∈ L i, f a ∈ L i) →
        finrank ℝ P < finrank ℝ D
end F25
