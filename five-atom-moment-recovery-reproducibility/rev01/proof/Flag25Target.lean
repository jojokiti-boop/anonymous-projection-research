import Base25
open Module LinearMap F24
noncomputable section
namespace F25
variable (K : Type) [Field K] {I X Y : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

def prodEval25 (x : I → X) (y : I → Y) :
    (X →ₗ[K] Y →ₗ[K] K) →ₗ[K] (I → K) where
  toFun f i := f (x i) (y i)
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

def uncover25 (x : I → X) (y : I → Y) : Prop :=
  ∀ f : Dual K X, f ≠ 0 → ∀ g : Dual K Y, g ≠ 0 → ∃ i, f (x i) * g (y i) ≠ 0

def FlagClaim : Prop :=
  ∀ {K I X Y : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y],
    0 < finrank K X → 0 < finrank K Y →
    ∀ (x : I → X) (y : I → Y), uncover25 K x y →
      finrank K X + finrank K Y ≤ finrank K (range (prodEval25 K x y)) + 1

def ProjectClaim : Prop :=
  ∀ {k : ℕ} {X Y Z W : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
    (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (t : Y ≃ₗ[ℝ] Dual ℝ Y),
    Side25 k x L q → Side25 k y M t →
    ∀ (p : X →ₗ[ℝ] Z) (s : Y →ₗ[ℝ] W), Function.Surjective p → Function.Surjective s →
    0 < finrank ℝ Z → 0 < finrank ℝ W →
      finrank ℝ Z + finrank ℝ W ≤ finrank ℝ (range (pairedEval24 (p ∘ x) (s ∘ y))) + 1
end F25
