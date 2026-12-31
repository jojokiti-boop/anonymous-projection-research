import WeightsTarget

noncomputable section
namespace F20
open F18

def unitMass (n : ℕ) : Masses n := (fun _ => 1,fun _ => 1)

/-- Every input array, arbitrary entries and repetitions, equal scalar
mass in each fiber, unequal uncentered matrix. -/
def LowerClaim : Prop :=
  ∀ (k m : ℕ), 4 ≤ k → m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
    ∃ X Y : Fin 5 → Fin k → ℝ,
      agree (unitMass 5) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 5) X Y

/-- Strong version before padding. -/
def TripleClaim : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → m ≤ 2*k-1 → ∀ H : Fin m → Fin k → ℝ,
    ∃ X Y : Fin 3 → Fin k → ℝ,
      agree (unitMass 3) (reports H X) (reports H Y) ∧
        ¬ moments (unitMass 3) X Y
end F20
