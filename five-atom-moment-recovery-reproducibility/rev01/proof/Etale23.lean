import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

namespace F23

/-- The evaluation map at a transcendence basis is formally étale in
characteristic zero, without a finiteness condition on the extension. -/
theorem polynomialEtale23 {K F σ : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (u : σ → F) (hu : IsTranscendenceBasis K u) :
    letI := (MvPolynomial.aeval (R := K) u).toAlgebra
    Algebra.FormallyEtale (MvPolynomial σ K) F := by
  letI := (MvPolynomial.aeval (R := K) u).toAlgebra
  let P := MvPolynomial σ K
  let L := IntermediateField.adjoin K (Set.range u)
  let e := hu.1.aevalEquivField
  letI : Algebra P L :=
    (e.toRingEquiv.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  haveI : IsScalarTower P L F := IsScalarTower.of_algebraMap_eq fun p =>
    (hu.1.aevalEquivField_algebraMap_apply_coe p).symm
  haveI : Algebra.FormallyEtale P (FractionRing P) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallyEtale P L := Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (R := P) (fun _ => rfl))
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI : Algebra.IsAlgebraic L F := hu.isAlgebraic_field
  haveI : Algebra.FormallyEtale L F := Algebra.FormallyEtale.of_isSeparable L F
  exact Algebra.FormallyEtale.comp P L F

end F23
