import Merge22
import Profile22
open Module LinearMap F18 F19
open scoped Classical
noncomputable section
namespace F22
def cuts22 {I E W : Type} (C : I → (E → ℝ) →ₗ[ℝ] (W → ℝ)) : Prop :=
  ∀ i j l, ∃ q : ℚ, C i (Pi.single j 1) l = (q : ℝ)

/-- One generator chart, then the assertion for every independent
extension of H and every complementary opposite. No maximality input. -/
def ApplyClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → (E → ℝ) →ₗ[ℝ] (W → ℝ)), cuts22 C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    (∀ L : I → V → ℝ, finrank ℝ (range (incidence C L)) ≤ finrank ℝ (range (incidence C H))) ∧
    ∃ G : ((I × V) → ℝ) → (V × E) → (V × E) → ℝ, chart22 G ∧
    ∀ t : V × E → ℝ, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
    ∃ A : (V → ℝ) →ₗ[ℝ] (E → ℝ),
      (∀ v e, A (Pi.single v 1) e = eval22 G (Function.uncurry H) t (v,e)) ∧
      (∀ i, C i (A (H i)) = 0) ∧ profile22 C A ∧
      ∀ {U : Type} [AddCommGroup U] [Module ℝ U]
        (J : I → U) (B : U →ₗ[ℝ] (E → ℝ))
        (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ)),
        (∀ q : (V → ℝ) →ₗ[ℝ] U →ₗ[ℝ] ℝ, ∑ i, q (H i) (J i) = 0) →
        Submodule.span ℝ (Set.range J) = ⊤ →
        (∀ i z, C i z = 0 → b z (B (J i)) = 0) →
        finrank ℝ (range A) + finrank ℝ (range B) = finrank ℝ (E → ℝ) →
        geometricRank22 C H A (fun i => b.toLinearMap.flip (B (J i)))
end F22
