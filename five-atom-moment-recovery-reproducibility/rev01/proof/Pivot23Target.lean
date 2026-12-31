import Mathlib.LinearAlgebra.Dual.Lemmas

namespace F23

/-- Every subspace admits a normalized chart on a subset of the ambient
coordinates. The pivot list can be empty, including for the zero subspace. -/
def PivotClaim : Prop :=
  ∀ {F E : Type} [Field F] [Fintype E] (S : Submodule F (E → F)),
    ∃ (J : Type) (_ : Fintype J) (p : J → E) (b : S ≃ₗ[F] (J → F)),
      ∀ x : S, ∀ j, b x j = x.val (p j)
end F23
