import Apply22Target
open Module LinearMap F18 F19 F22
open scoped Classical
noncomputable section
namespace F23

/-- Every solution at H is a combination of the same chart generators.
The coefficients for an arbitrary solution need not be independent. -/
def generates23 {I V E W : Type} [Fintype V] [Fintype E]
    (C : I → (E → ℝ) →ₗ[ℝ] (W → ℝ)) (H : I → V → ℝ)
    (G : ((I × V) → ℝ) → (V × E) → (V × E) → ℝ) : Prop :=
  ∀ X : (V → ℝ) →ₗ[ℝ] (E → ℝ), (∀ i, C i (X (H i)) = 0) →
    ∃ t : V × E → ℝ, ∀ v e,
      X (Pi.single v 1) e = eval22 G (Function.uncurry H) t (v,e)

/-- F22.ApplyClaim with the full generating property retained for that
very chart, before specialization at any jointly independent t. -/
def GenericClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → (E → ℝ) →ₗ[ℝ] (W → ℝ)), cuts22 C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    (∀ L : I → V → ℝ, finrank ℝ (range (incidence C L)) ≤ finrank ℝ (range (incidence C H))) ∧
    ∃ G : ((I × V) → ℝ) → (V × E) → (V × E) → ℝ, chart22 G ∧ generates23 C H G ∧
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
end F23
