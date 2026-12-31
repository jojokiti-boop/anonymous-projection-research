import Odd21
import Frame21
noncomputable section
open Module LinearMap F18 F19 F21
namespace F22

/-- A rank-three quotient of a full-spark array contains a projective frame,
even when one of the eight projected vectors vanishes. -/
def OneFrameClaim : Prop :=
  ∀ {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X],
    finrank K V = 4 → finrank K X = 3 →
    ∀ (H : Fin 8 → V) (A : V →ₗ[K] X),
    fullSpark21 (K := K) 4 H → Function.Surjective A →
    ∃ e : Basis (Fin 3) K X, (∀ j, ∃ i, A (H i) = e j) ∧
      ∃ i, ∀ j, e.coord j (A (H i)) ≠ 0

def oneMaps22 {K X E : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup E] [Module K E]
    (L : Fin 8 → Submodule K X) (P : Fin 8 → Submodule K E) :
    Submodule K (X →ₗ[K] E) where
  carrier := {f | ∀ i x, x ∈ L i → f x ∈ P i}
  zero_mem' := by intro i x _; exact (P i).zero_mem
  add_mem' := by intro f g h k i x hx; exact (P i).add_mem (h i x hx) (k i x hx)
  smul_mem' := by intro c f h i x hx; exact (P i).smul_mem c (h i x hx)

/-- The projected tensor bound gives the needed coincidence of the target
subspaces. No coincidence or equality of their dimensions is assumed. -/
def OneCommonClaim : Prop :=
  ∀ {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (L : Fin 8 → Submodule K X) (P : Fin 8 → Submodule K E),
    (∀ i, L i ≠ ⊥) → (∀ i, finrank K (P i) ≤ 4) →
    (∃ e : Basis (Fin 3) K X, (∀ j, ∃ i, e j ∈ L i) ∧
      ∃ i, ∃ x ∈ L i, ∀ j, e.coord j x ≠ 0) →
    12 ≤ finrank K (oneMaps22 L P) →
    ∃ D : Submodule K E, finrank K D = 4 ∧ ∀ i, P i = D

/-- k=4 rank-three case with the two actual Gale solutions. The projected
tensor estimate is expressed by a dimension lower bound on maps on S.
The remaining assumptions include line intersections, nondegeneracy on
the opposite perpendicular, and maximal incidence rank. The incidence
nullity, common four-space and balanced lift dimensions are not inputs. -/
def OneGaleClaim : Prop :=
  ∀ {K V E W : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W],
    finrank K V = 4 → finrank K E = 8 →
    ∀ (C : Fin 8 → E →ₗ[K] W) (H J : Fin 8 → V)
      (A B : V →ₗ[K] E) (b : E ≃ₗ[K] (E →ₗ[K] K)),
    (∀ M : Fin 8 → V, finrank K (range (incidence C M)) ≤ finrank K (range (incidence C H))) →
    fullSpark21 (K := K) 4 H →
    (∀ f : V →ₗ[K] V →ₗ[K] K, ∑ i, f (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    (∀ i, C i (A (H i)) = 0) → (∀ i, C i (B (J i)) = 0) →
    finrank K (range A) = 3 → finrank K (range B) = 3 →
    (∀ i, slotDim21 (k := 4) C A i = 1) →
    let S := range A
    let R := (range B).dualAnnihilator.comap b.toLinearMap
    let L := fun i => (ker (C i)).comap S.subtype
    let P := fun i => R ⊓ (S ⊔ ker (C i))
    (∀ x ∈ R, (∀ y ∈ R, b x y = 0) → x = 0) →
    12 ≤ finrank K (oneMaps22 L P) →
    ∃ Ω : (Fin 8 → V) →ₗ[K] (Fin 8 → V) →ₗ[K] K,
      (∀ F, Ω F F = 0) ∧
      finrank K (range Ω) = finrank K (ker (incidence C H)) ∧
      Even (finrank K (ker (incidence C H))) ∧ finrank K (ker (incidence C H)) ≠ 1

end F22
