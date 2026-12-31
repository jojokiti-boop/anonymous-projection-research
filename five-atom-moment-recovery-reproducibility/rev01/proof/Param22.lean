import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped Classical
open Module LinearMap Submodule
noncomputable section
namespace F22
variable {D I J U B : Type}
abbrev table22 (I : Type) := I → ℝ
def val22 (a : D → ℝ) := MvPolynomial.eval₂Hom (Rat.castHom ℝ) a
def poly22 (f : (D → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial D ℚ, ∀ a, f a = val22 a p
def joint22 (a : D → ℝ) (u : I → ℝ) := Sum.elim a u
def matPoly22 (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)) : Prop :=
  ∀ i j, poly22 (fun h => L h (Pi.single i 1) j)
def top22 [Fintype I] (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ)) (a : D → ℝ) :=
  ∀ b, finrank ℝ (range (L b)) ≤ finrank ℝ (range (L a))
def chart22 (G : (D → ℝ) → I → I → ℝ) : Prop :=
  ∀ i j, poly22 (fun h => G h i j)
def eval22 [Fintype I] (G : (D → ℝ) → I → I → ℝ) (h : D → ℝ) (t : I → ℝ) :=
  ∑ i, t i • G h i
def read22 (f : (I → ℝ) →ₗ[ℝ] (U → ℝ) →ₗ[ℝ] (B → ℝ)) : Prop :=
  ∀ i j l, ∃ q : ℚ, f (Pi.single i 1) (Pi.single j 1) l = (q : ℝ)
end F22
