import Real23Target
import Flags23Target
import Transfer23Target
import Pairs23Target
open Module LinearMap F18 F22
open scoped Classical
noncomputable section
namespace F23

variable {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]

/-- Includes actual existence of the image chart and every choice of pivots. -/
def image23 (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  (∀ i, C i (A (H i)) = 0) ∧ motion23 C H A ∧
  (∃ (J : Type) (_ : Fintype J) (p : J → E) (b : range A ≃ₗ[ℝ] (J → ℝ)),
    ∀ x : range A, ∀ j, b x j = x.val (p j)) ∧
  degrees23 C A ∧
  (finrank ℝ (tangent22 C (range A)) + finrank ℝ (V → ℝ) * finrank ℝ (range A) +
      (∑ i, finrank ℝ (range A ⊓ ker (C i) : Submodule ℝ (E → ℝ))) =
      Fintype.card I * finrank ℝ (range A) + finrank ℝ (ker (incidence C H))) ∧
  flags23 C H A ∧ tests23 C H A ∧
  (¬ Function.Injective A → ∀ z, z ∈ range A ↔ ∀ i, z ∈ range A ⊔ ker (C i))

/-- Five22 Lemma 5.2 with algebraic encoders. Choose free positions before t. -/
def ImageClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → RMap E W), fixed23 ℚ C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    ∃ (J : Type) (_ : Fintype J) (p : J → V × E)
      (b : ker (incidence C H) ≃ₗ[ℝ] (J → ℝ)),
      (∀ X : ker (incidence C H), ∀ j, b X j = X.val (Pi.single (p j).1 1) (p j).2) ∧
      (∃ t : J → ℝ, Function.Injective (val22 (joint22 (Function.uncurry H) t))) ∧
      ∀ t, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
      image23 C H (b.symm t).val

def max23 (C : I → RMap E W) (H : I → V → ℝ) : Prop :=
  ∀ L : I → V → ℝ, finrank ℝ (range (incidence C L)) ≤ finrank ℝ (range (incidence C H))

def probe23 (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  max23 C H ∧ profile22 C A ∧ universal23 C H A ∧ image23 C H A

/-- The same generator chart serves every independent extension. -/
def ChartClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → RMap E W), cuts22 C →
    ∀ H : I → V → ℝ, Function.Injective (val22 (Function.uncurry H)) →
    ∃ G, chart22 G ∧ generates23 C H G ∧
    (∃ t : V × E → ℝ, Function.Injective (val22 (joint22 (Function.uncurry H) t))) ∧
    ∀ t : V × E → ℝ, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
      ∃ A : RMap V E, (∀ v e, A (Pi.single v 1) e = eval22 G (Function.uncurry H) t (v,e)) ∧
        probe23 C H A
end F23
