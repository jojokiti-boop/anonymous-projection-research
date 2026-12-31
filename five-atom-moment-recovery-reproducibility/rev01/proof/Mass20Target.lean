import Reports
open F18 F19 LinearMap
noncomputable section
namespace F20

/-- Standard rational action, supplied locally to avoid importing another Mathlib layer. -/
scoped instance ratReal : Algebra ℚ ℝ where
  smul_def' := Rat.smul_def
  algebraMap := Rat.castHom _
  commutes' := Rat.cast_commute

/-- `true` requires every label to have strictly positive weight.
`false` allows zeros, e.g. for padding a shorter list. -/
def admissible (strict : Bool) (n : ℕ) : Set (Masses n) :=
  if strict then {w | (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2 i)}
  else nonnegative n

def rational (n : ℕ) : Set (Masses n) :=
  {w | (∀ i, ∃ a : ℚ, w.1 i = ↑a) ∧ (∀ i, ∃ b : ℚ, w.2 i = ↑b)}

/-- One sequence of rational linear maps works on all reals simultaneously.
The sequence obtained at each input represents that real number. -/
def ApproxClaim : Prop :=
  ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ,
    ∃ f : CauSeq ℚ abs, Real.mk f = x ∧ ∀ j, f j = L j x

/-- For all numbers of slots, arbitrary ties and every real additive test,
a single finite rational menu suffices. The scalar tables and the test stay fixed. -/
def RationalMenuClaim : Prop :=
  ∀ (strict : Bool) (n : ℕ), ∃ T : Finset (Masses n),
    (↑T : Set _) ⊆ admissible strict n ∩ rational n ∧
    ∀ (m : ℕ) (X Y : Fin m → Fin n → ℝ) (u v : Fin n → ℝ),
    (∀ w ∈ admissible strict n, agree w X Y → equalSum w u v) ↔
    (∀ w ∈ T, agree w X Y → equalSum w u v)

/-- From arbitrary real masses to finitely many rationally weighted kernel tests.
No genericity, no prior restriction on ties and no rank assumptions. -/
def RationalFiveClaim : Prop :=
  ∀ strict : Bool, ∃ T : Finset (Masses 5),
    (↑T : Set _) ⊆ admissible strict 5 ∩ rational 5 ∧
    ∀ (k m : ℕ) (H : Fin m → Fin k → ℝ),
      (∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ admissible strict 5,
        agree w (reports H X) (reports H Y) → moments w X Y) ↔
      (∀ w ∈ T, ∀ p : Fin m → Tag, (∀ j, budget w (p j)) →
        ∀ A ∈ ker (incidence (fun j => encoder (p j)) H),
        moments w (sites A Sum.inl) (sites A Sum.inr))
end F20
