import Line24
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

variable {I X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def cross25 (L : I → Submodule ℝ X) (u v i : I) : Prop :=
  finrank ℝ (L i) = 2 ∧ finrank ℝ (L i ⊓ L u : Submodule ℝ X) = 1 ∧
    finrank ℝ (L i ⊓ L v : Submodule ℝ X) = 1

def q25 [Fintype I] (L : I → Submodule ℝ X) (u v : I) : ℕ :=
  min 3 (((Finset.univ.filter (cross25 L u v)).image L).card)

def eps25 (L : I → Submodule ℝ X) (u v : I) : ℕ :=
  if ∃ i, finrank ℝ (L i) = 2 ∧ Disjoint (L i) (L u) ∧ Disjoint (L i) (L v) then 1 else 0

structure Side25 (k : ℕ) (x : Fin (2*k) → X) (L : Fin (2*k) → Submodule ℝ X)
    (q : X ≃ₗ[ℝ] Dual ℝ X) : Prop where
  dim : finrank ℝ X = 4
  sym : ∀ a b, q a b = q b a
  nul : ∀ i, ∀ a ∈ L i, ∀ b ∈ L i, q a b = 0
  mem : ∀ i, x i ∈ L i
  small : ∀ i, finrank ℝ (L i) ≤ 2
  zero : ∀ i, x i = 0 ↔ L i = ⊥
  spread : ∀ p : Finset (Fin (2*k)), min k p.card + 4 ≤
    finrank ℝ (Submodule.span ℝ (x '' (p : Set _))) + k
  few : ∀ U : Submodule ℝ X, finrank ℝ U < 4 →
    (Finset.univ.filter (fun i => x i ∈ U)).card + 4 ≤ finrank ℝ U + k

structure Link25 (k : ℕ) (x : Fin (2*k) → X) (y : Fin (2*k) → Y)
    (L : Fin (2*k) → Submodule ℝ X) (M : Fin (2*k) → Submodule ℝ Y)
    (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)) : Prop where
  same : ∀ i, finrank ℝ (L i) = finrank ℝ (M i)
  meet : ∀ i j, finrank ℝ (L i ⊓ L j : Submodule ℝ X) =
    finrank ℝ (M i ⊓ M j : Submodule ℝ Y)
  test : ∀ a i, x i ∈ L a ↔ y i ∈ M a
  prop : ∀ a i j, (∃ c : ℝ, x i - c • x j ∈ L a) ↔ (∃ c : ℝ, y i - c • y j ∈ M a)
  van : ∀ g ∈ D, ∀ i, ∀ a ∈ L i, ∀ b ∈ M i, g a b = 0
  even : Even (finrank ℝ D)
  low : 4*k + 1 ≤ finrank ℝ D + ∑ i, finrank ℝ (L i)
end F25
