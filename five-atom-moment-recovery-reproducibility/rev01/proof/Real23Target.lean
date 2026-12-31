import Motion23Target
import Generic23Target
open Module LinearMap F22 F18
open scoped Classical
noncomputable section
namespace F23

/-- Pivot parameterization with the original base H fixed first. -/
def RealClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E]
    (C : I → RMap E W), fixed23 ℚ C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    ∃ (J : Type) (_ : Fintype J) (p : J → V × E)
      (b : ker (incidence C H) ≃ₗ[ℝ] (J → ℝ)),
      (∀ X : ker (incidence C H), ∀ j, b X j = X.val (Pi.single (p j).1 1) (p j).2) ∧
      (∃ t : J → ℝ, Function.Injective (val22 (joint22 (Function.uncurry H) t))) ∧
      ∀ t, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
      motion23 C H (b.symm t).val

/-- Retain the redundant polynomial chart in the F22 rational route. -/
def RedundantClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E]
    (C : I → RMap E W), fixed23 ℚ C →
    ∀ (H : I → V → ℝ) (G : ((I × V) → ℝ) → (V × E) → (V × E) → ℝ),
    chart22 G → generates23 C H G →
    ∀ t, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
    ∀ A : RMap V E, (∀ v e, A (Pi.single v 1) e = eval22 G (Function.uncurry H) t (v,e)) →
    (∀ i, C i (A (H i)) = 0) → motion23 C H A

/-- Equality over every algebraic intermediate field, for all image pivots. -/
def degrees23 {V E W I : Type} [Fintype E] (C : I → RMap E W) (A : RMap V E) : Prop :=
  ∀ K : IntermediateField ℚ ℝ, (∀ a : K, IsAlgebraic ℚ (a : ℝ)) →
    ∀ {J : Type} [Fintype J] (p : J → E) (b : range A ≃ₗ[ℝ] (J → ℝ)),
    (∀ x : range A, ∀ j, b x j = x.val (p j)) →
    Algebra.trdeg K (coordinates23 (K := K) (range A) b) =
      (finrank ℝ (tangent22 C (range A)) : Cardinal)

def OntoClaim : Prop :=
  ∀ {I V E W : Type} [Fintype E] (C : I → RMap E W), fixed23 ℚ C →
    ∀ (H : I → V → ℝ) (A : RMap V E),
    (∀ i, C i (A (H i)) = 0) → motion23 C H A →
    degrees23 C A
end F23
