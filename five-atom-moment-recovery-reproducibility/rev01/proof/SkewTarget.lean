import Second
import GaleParity
open LinearMap Module
namespace F19

/-- A skew form attached to any solution and any functional annihilating
the image at a maximum. Its values use *any* first lift. -/
def SkewClaim : Prop :=
  ∀ {K Z X Y : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (L : Z →ₗ[K] X →ₗ[K] Y) (h : Z),
    (∀ z, finrank K (range (L z)) ≤ finrank K (range (L h))) →
    ∀ (a : X) (w : Y →ₗ[K] K), L h a = 0 → (∀ x, w (L h x) = 0) →
    ∃ Ω : Z →ₗ[K] Z →ₗ[K] K,
      (∀ u, ∃ b, L h b = L u a) ∧
      (∀ u b, L h b = L u a → ∀ v, Ω u v = w (L v b)) ∧
      (∀ u, Ω u u = 0) ∧ (∀ u v, Ω u v + Ω v u = 0) ∧
      Even (finrank K (range Ω))

end F19
