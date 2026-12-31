import Grass23Target
noncomputable section
open Module LinearMap F22
namespace F23

/-- The chart field is detected by ambient derivations on the plane.
The action has rank exactly tau at every plane, including special ones. -/
def ExactClaim : Prop :=
  ∀ {K F E W I : Type} [Field K] [Field F] [CharZero K] [Algebra K F] [Fintype E]
    (C : I → (E → F) →ₗ[F] (W → F)) (S : Submodule F (E → F))
    (T : Derivation K F F →ₗ[F] tangent22 C S),
    (∀ d (x : S), (T d).val x = S.mkQ (fun e => d (x.val e))) →
    ∀ {J : Type} [Fintype J] (p : J → E)
    (b : S ≃ₗ[F] (J → F)), (∀ x : S, ∀ j, b x j = x.val (p j)) →
    let L := coordinates23 (K := K) S b
    (∀ d, T d = 0 ↔ ∀ x : L, d (x : F) = 0) ∧
    Algebra.trdeg K L = (finrank F (range T) : Cardinal)
end F23
