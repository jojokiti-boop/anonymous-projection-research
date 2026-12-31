import Free23Target
namespace F23

def DetectClaim : Prop :=
  ∀ {D : Type} [Fintype D] (x : D → ℝ),
    (∀ u : D → ℝ, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d (x j) = u j) →
    Function.Injective (F22.val22 x)

end F23
