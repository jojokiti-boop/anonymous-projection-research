import Generic20
import Lower20
open F18 F19 F20 LinearMap
noncomputable section
namespace F21

abbrev Four := Fin 4 → ℝ
abbrev Eight := Four × Four
abbrev Form := Four →ₗ[ℝ] Four →ₗ[ℝ] ℝ
abbrev Cut := Eight →ₗ[ℝ] Values
def rat (x : ℝ) := ∃ q : ℚ, x = ↑q
def rvec (x : Four) := ∀ i, rat (x i)

def positiveForm (b : Form) : Prop :=
  (∀ x y, b x y = b y x) ∧ (∀ x, x ≠ 0 → 0 < b x x) ∧
  ∀ x y, rvec x → rvec y → rat (b x y)

def slotOK (b d : Form) (c : Cut) : Prop :=
  (∀ x : Eight, rvec x.1 → rvec x.2 → ∀ l, rat (c x l)) ∧
  ∀ x y : Eight, c x = 0 → c y = 0 → b x.1 y.1 = d x.2 y.2

def nullImage {k : ℕ} (H : Fin (2*k) → Fin k → ℝ)
    (b d : Form) (C : Fin (2*k) → Cut) : Prop :=
  ∀ A : (Fin k → ℝ) →ₗ[ℝ] Eight, (∀ i, C i (A (H i)) = 0) →
    ∀ u v, b (A u).1 (A v).1 = d (A u).2 (A v).2

/-- Fixed-array incidence. The slots need only be totally null. -/
def eightAt {k : ℕ} (H : Fin (2*k) → Fin k → ℝ) : Prop :=
  ∀ (b d : Form) (C : Fin (2*k) → Cut),
    positiveForm b → positiveForm d → (∀ i, slotOK b d (C i)) → nullImage H b d C

/-- Pure geometric input, one chart per fixed rational incidence problem.
This proposition is not assumed as a project axiom. -/
def linearOpen (k : ℕ) : Prop :=
  ∀ (b d : Form) (C : Fin (2*k) → Cut),
    positiveForm b → positiveForm d → (∀ i, slotOK b d (C i)) →
    ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧
      ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → nullImage H b d C

/-- One array, no genericity, no assumption that the probes span. -/
def CenterClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ H : Fin (2*k) → Fin k → ℝ, eightAt H → recovers H

/-- Independence and one pure linear statement suffice. -/
def IndependentClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (∃ H : Fin (2*k) → Fin k → ℝ, Function.Injective (atArray H) ∧ eightAt H) →
    ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
      ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H

/-- A separate per-system open geometric hypothesis, followed by a single
open for actual populations and the unconditional shorter-array failure. -/
def ThresholdBridgeClaim : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (linearOpen k →
      ∃ p : MvPolynomial (Vars k (2*k)) ℚ, p ≠ 0 ∧ inhabitedByRat p ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H p ≠ 0 → recovers H) ∧
    (∀ m : ℕ, m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
      ∃ X Y : Fin 5 → Fin k → ℝ, agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y)
end F21
