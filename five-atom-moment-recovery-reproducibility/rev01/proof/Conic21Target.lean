import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation
open Module LinearMap Submodule
open scoped Classical
noncomputable section
namespace F21

/-- Rank sum bound for a full-support relation, stated after contraction
with every covector on the first space. -/
def TensorRankClaim : Prop :=
  ∀ {K I V W : Type} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (x : I → V) (y : I → W) (c : I → K), (∀ i, c i ≠ 0) →
    (∀ f : V →ₗ[K] K, ∑ i, (c i * f (x i)) • y i = 0) →
    finrank K (span K (Set.range x)) + finrank K (span K (Set.range y)) ≤ Fintype.card I

def sqSegre {K : Type} [Field K] (v : Fin 4 → K) :
    Dual K (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  (Dual.eval K (Fin 4 → K) v).smulRight v

def segrePt {K : Type} [Field K] (x y : K) : Fin 4 → K := ![1,x,y,x*y]

/-- For distinct affine pairs on two conics, low product rank forces
a projectivity with at most R−5 exceptions. Via regrouping the tensor
factors the paired binary squares have rank R as defined here. -/
def ConicClaim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] (x y : I → K),
    7 ≤ Fintype.card I → Function.Injective x → Function.Injective y →
    let R := finrank K (span K (Set.range (fun i => sqSegre (segrePt (x i) (y i)))))
    R ≤ 6 → ∃ a b c d : K, a*d ≠ b*c ∧
      5 + (Finset.univ.filter (fun i => a + b*x i + c*y i + d*(x i*y i) ≠ 0)).card ≤ R
end F21
