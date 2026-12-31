import Merge22
open Module LinearMap F18 F19
noncomputable section
namespace F22

/-- No opposite, pairing, independence or characteristic restriction.
The inequality even holds when the incidence rank is not maximal.
Equality follows from the two maximum-rank tests alone. -/
def BalanceClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V) (A : V →ₗ[K] E),
    (∀ i, C i (A (H i)) = 0) →
    let lhs := finrank K (tangent22 C (range A)) + finrank K V * finrank K (range A) +
      (∑ i, finrank K (range A ⊓ ker (C i) : Submodule K E))
    let rhs := Fintype.card I * finrank K (range A) + finrank K (ker (incidence C H))
    lhs ≤ rhs ∧
    ((∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
      profile22 C A → lhs = rhs ∧
      ∀ F Y, incidence C H Y = incidence C F A → ∃ g, represents22 C A g Y)
end F22
