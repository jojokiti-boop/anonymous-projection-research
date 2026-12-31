import Exact23Target
import Fields23
import Rank23
noncomputable section
open Module LinearMap F22
open scoped Classical
namespace F23
variable {K F E W I : Type} [Field K] [Field F] [CharZero K] [Algebra K F]

theorem const23 (d : Derivation K F F) {x : F} (h : IsAlgebraic K x) : d x = 0 := by
  have ne := (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K x)
  have eq := d.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left ne

omit [CharZero K] in
theorem sum23 [Fintype E] (x : E → F) : (∑ e, x e • (Pi.single e 1 : E → F)) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem commute23 [Fintype E] (C : I → (E → F) →ₗ[F] (W → F))
    (c : fixed23 K C) (d : Derivation K F F) (i : I) (x : E → F) :
    C i (fun e => d (x e)) = fun w => d (C i x w) := by
  funext w
  change C i (fun e => d (x e)) w = d (C i x w)
  conv_lhs => rw [← sum23 (fun e => d (x e)), map_sum, Finset.sum_apply]
  conv_rhs => rw [← sum23 x, map_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    d.leibniz, const23 d (c i e w), smul_zero, zero_add, smul_eq_mul, mul_comm]

variable (S : Submodule F (E → F))
omit [CharZero K] in
theorem quotientZero23 (x : E → F) : S.mkQ x = 0 ↔ x ∈ S :=
  Submodule.Quotient.mk_eq_zero _

def qDiff23 (d : Derivation K F F) : S →ₗ[F] ((E → F) ⧸ S) where
  toFun x := S.mkQ (fun e => d (x.val e))
  map_add' := by
    intro x y
    rw [← map_add]
    congr 1
    funext e
    exact map_add d _ _
  map_smul' := by
    intro a x
    have eq : (fun e => d ((a • x : S).val e)) =
        a • (fun e => d (x.val e)) + d a • x.val := by
      funext e
      change d (a * x.val e) = a * d (x.val e) + d a * x.val e
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (d a)]
    rw [eq, map_add, map_smul, map_smul, (quotientZero23 S x.val).mpr x.property,
      smul_zero, add_zero]
    rfl

theorem actionClaim : ActionClaim := by
  intro K F E W I _ _ _ _ _ C c S
  have ht (d : Derivation K F F) : qDiff23 S d ∈ tangent22 C S := by
    intro i x h
    refine ⟨fun e => d (x.val e), mem_ker.mpr ?_, rfl⟩
    rw [commute23 C c, h]
    exact funext fun _ => map_zero d
  let T : Derivation K F F →ₗ[F] tangent22 C S :=
    { toFun d := ⟨qDiff23 S d, ht d⟩
      map_add' := by
        intro d f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact map_add S.mkQ (fun e => d (x.val e)) (fun e => f (x.val e))
      map_smul' := by
        intro a d
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact map_smul S.mkQ a (fun e => d (x.val e)) }
  exact ⟨T, fun _ _ => rfl⟩
end F23
