import Base25
open Module LinearMap
noncomputable section
namespace F25

/-- Finite Gram matching relative to a given isometry. The field need
not be ordered. Anisotropy is required only in the target, and the
ambient spaces need not be finite-dimensional. -/
def ReflectClaim : Prop :=
  ∀ {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype I]
    (p : V →ₗ[K] Dual K V) (q : W →ₗ[K] Dual K W),
    (∀ a b, q a b = q b a) → (∀ a, q a a = 0 → a = 0) →
    ∀ f₀ : V ≃ₗ[K] W, (∀ a b, q (f₀ a) (f₀ b) = p a b) →
    ∀ (x : I → V) (y : I → W), (∀ i j, p (x i) (x j) = q (y i) (y j)) →
    ∃ f : V ≃ₗ[K] W, (∀ a b, q (f a) (f b) = p a b) ∧ ∀ i, f (x i) = y i

end F25
