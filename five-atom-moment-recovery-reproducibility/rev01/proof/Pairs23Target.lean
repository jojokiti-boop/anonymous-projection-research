import Motion23Target
import Generic23Target
import Propagate22
open Module LinearMap F22 F18
open scoped Classical
noncomputable section
namespace F23

def entries23 {V E : Type} (A : RMap V E) (p : V × E) := A (Pi.single p.1 1) p.2

def universal23 {I V E W : Type} [Fintype V] [Fintype E]
    (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  ∀ p : MvPolynomial ((I × V) ⊕ (V × E)) ℚ,
    val22 (joint22 (Function.uncurry H) (entries23 A)) p = 0 →
    ∀ R : I → V → ℝ,
    (∀ L : I → V → ℝ, finrank ℝ (range (incidence C L)) ≤ finrank ℝ (range (incidence C R))) →
    ∀ Y : RMap V E, (∀ i, C i (Y (R i)) = 0) →
    val22 (joint22 (Function.uncurry R) (entries23 Y)) p = 0

/-- The same array, chart and solution as in the redundant motion
criterion test every rational polynomial on all maximum fibres. -/
def PairsClaim : Prop :=
  ∀ {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → RMap E W), cuts22 C →
    ∀ (H : I → V → ℝ) (G : ((I × V) → ℝ) → (V × E) → (V × E) → ℝ),
    chart22 G → generates23 C H G →
    ∀ t, Function.Injective (val22 (joint22 (Function.uncurry H) t)) →
    ∀ A : RMap V E, (∀ v e, A (Pi.single v 1) e = eval22 G (Function.uncurry H) t (v,e)) →
    (∀ i, C i (A (H i)) = 0) → universal23 C H A

end F23
