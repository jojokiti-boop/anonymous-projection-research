import Tangent22Target
import Fields23Target
open Module LinearMap F22
open scoped Classical
noncomputable section
namespace F23

/-- The inverse of the row restriction is the identity-pivot basis matrix. -/
def coordinates23 {K F J E : Type} [Field K] [Field F] [Algebra K F]
    (S : Submodule F (E → F)) (b : S ≃ₗ[F] (J → F)) : IntermediateField K F :=
  IntermediateField.adjoin K (Set.range (fun z : J × E => (b.symm (Pi.single z.1 1)).val z.2))

def fixed23 (K : Type) [Field K] {F E W I : Type} [Field F] [Algebra K F]
    (C : I → (E → F) →ₗ[F] (W → F)) : Prop :=
  ∀ i e w, IsAlgebraic K (C i (Pi.single e 1) w)

/-- The derivative on S, without a motion or intersection-basis assumption. -/
def ActionClaim : Prop :=
  ∀ {K F E W I : Type} [Field K] [Field F] [CharZero K] [Algebra K F] [Fintype E]
    (C : I → (E → F) →ₗ[F] (W → F)), fixed23 K C →
    ∀ S : Submodule F (E → F),
    ∃ T : Derivation K F F →ₗ[F] tangent22 C S,
      ∀ d (x : S), (T d).val x = S.mkQ (fun e => d (x.val e))

/-- Five22, Lemma 5.2, upper inequality, for every pivot chart. -/
def GrassClaim : Prop :=
  ∀ {K F E W I : Type} [Field K] [Field F] [CharZero K] [Algebra K F] [Fintype E]
    (C : I → (E → F) →ₗ[F] (W → F)), fixed23 K C →
    ∀ (S : Submodule F (E → F)) {J : Type} [Fintype J] (p : J → E)
    (b : S ≃ₗ[F] (J → F)), (∀ x : S, ∀ j, b x j = x.val (p j)) →
    Algebra.trdeg K (coordinates23 (K := K) S b) ≤ (finrank F (tangent22 C S) : Cardinal)
end F23
