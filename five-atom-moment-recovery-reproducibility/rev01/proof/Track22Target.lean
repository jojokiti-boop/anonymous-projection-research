import Jet
noncomputable section
open Module LinearMap F19
namespace F22

/-- Maximum tested only over solutions at points of maximum pencil rank.
This is a scalar rank comparison, with no tangent or derivative hypothesis. -/
def readMax22 {K Z X W V E : Type} [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] (P : Z →ₗ[K] X →ₗ[K] W) (_a : Z) (x : X)
    (f : X →ₗ[K] V →ₗ[K] E) : Prop :=
  ∀ b, (∀ c, finrank K (range (P c)) ≤ finrank K (range (P b))) →
    ∀ y, P b y = 0 → finrank K (range (f y)) ≤ finrank K (range (f x))

/-- One linear choice of lifts respects every maximal linear matrix readout,
including at zero readout rank. The field need not carry a topology. -/
def TrackClaim : Prop :=
  ∀ {K Z X W : Type} [Field K] [Infinite K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W] (P : Z →ₗ[K] X →ₗ[K] W) (a : Z),
    (∀ b, finrank K (range (P b)) ≤ finrank K (range (P a))) →
    ∀ x, P a x = 0 → ∃ R : W →ₗ[K] X, kernelChart P a R ∧
    ∀ u, P a (R (P u x)) = P u x ∧
    ∀ {V E : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
       [AddCommGroup E] [Module K E] (f : X →ₗ[K] V →ₗ[K] E),
    readMax22 P a x f → ∀ v, f x v = 0 → f (R (P u x)) v ∈ range (f x)
end F22
