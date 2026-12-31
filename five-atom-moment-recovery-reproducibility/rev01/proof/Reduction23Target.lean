import Motion23Target
import Center21
import Apply22Target
open F18 F19 F20 F21 F22
open scoped Classical
noncomputable section
namespace F23

abbrev Slots23 := Fin 4 ⊕ Fin 4
abbrev Space23 := Slots23 → ℝ
abbrev Pair23 := Space23 ≃ₗ[ℝ] (Space23 →ₗ[ℝ] ℝ)

/-- Two rational positive definite four-dimensional blocks in fixed
coordinates give signature (4,4). Perfection is encoded in the type.
The explicit coefficient and symmetry tests are included for reuse. -/
def splitRat23 (b : Pair23) : Prop :=
  (∃ p d : Form, positiveForm p ∧ positiveForm d ∧
    ∀ x y, b x y = p (x ∘ Sum.inl) (y ∘ Sum.inl) - d (x ∘ Sum.inr) (y ∘ Sum.inr)) ∧
  (∀ x y, b x y = b y x) ∧
  (∀ j l, rat (b (Pi.single j 1) (Pi.single l 1)))

/-- Rational block instance of Five22 Proposition 3.1. The output index
of a cut is the actual ten-label sum F19.Labels. No rank of a slot is fixed. -/
def flatEight23 (k : ℕ) : Prop :=
  ∀ H : Fin (2*k) → Fin k → ℝ, Function.Injective (atArray H) →
  ∀ C : Fin (2*k) → RMap Slots23 Labels, cuts22 C →
  ∀ b : Pair23, splitRat23 b →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    ∀ A : RMap (Fin k) Slots23, (∀ i, C i (A (H i)) = 0) →
      ∀ v w, b (A v) (A w) = 0

/-- Only the open upper bound depends on the incidence proposition.
The same polynomial serves all populations. No root-array guarantee here. -/
def ReductionClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (flatEight23 k →
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y)

end F23
