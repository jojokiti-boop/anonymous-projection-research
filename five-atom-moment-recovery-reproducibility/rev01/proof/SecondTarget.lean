import Gale
open LinearMap Module
namespace F19

/-- Any first lift at a rank-maximal pencil can be prolonged one more step. -/
def SecondClaim : Prop :=
  ∀ {K X W : Type} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (P Q : X →ₗ[K] W),
    (∀ t : K, finrank K (range (t • P - Q)) ≤ finrank K (range P)) →
    ∀ x y, P x = 0 → P y = Q x → Q y ∈ range P

end F19
