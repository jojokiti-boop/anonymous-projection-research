import Base24
open Module LinearMap
noncomputable section
namespace F25

/-- Each of at most three pairs of projectively distinct nonzero
vectors imposes one independent constraint on bilinear forms.
No distinctness across the two different spaces is needed. -/
def ThreeCostClaim : Prop :=
  ∀ {I D X Y : Type} [Fintype I]
    [AddCommGroup D] [Module ℝ D]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y],
    Fintype.card I ≤ 3 →
    ∀ (x : I → X) (y : I → Y), (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
    (∀ i j, ∀ c : ℝ, x i = c • x j → i = j) →
    (∀ i j, ∀ c : ℝ, y i = c • y j → i = j) →
    ∀ f : D →ₗ[ℝ] (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ), (∀ d i, f d (x i) (y i) = 0) →
    finrank ℝ (range f) + Fintype.card I ≤ finrank ℝ X * finrank ℝ Y

end F25
