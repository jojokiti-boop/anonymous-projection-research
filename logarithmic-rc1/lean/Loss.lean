import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Delete

/-!
A specialization loss estimate for any square polynomial minor
with nonzero determinant. No simplicity of its roots is assumed.
-/

namespace Erasure
noncomputable section
open Matrix Polynomial Module Finset

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem aligned_basis (S : Submodule K (ι → K)) :
    ∃ (B : Basis ι K (ι → K)) (I : Finset ι),
      I.card = finrank K S ∧ ∀ j ∈ I, B j ∈ S := by
  classical
  obtain ⟨T,h⟩ := S.exists_isCompl
  let e := S.prodEquivOfIsCompl T h
  let b := finBasis K S
  let c := finBasis K T
  let a : Fin (finrank K S) ⊕ Fin (finrank K T) ≃ ι :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Submodule.finrank_add_eq_of_isCompl h,
        Module.finrank_pi_fintype];simp)
  let f (i : Fin (finrank K S)) := a (.inl i)
  have inj : Function.Injective f := fun _ _ g => Sum.inl.inj (a.injective g)
  refine ⟨((b.prod c).map e).reindex a,univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  unfold f
  rw [Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply]
  have eq : (b.prod c) (.inl i) = (b i,0) := by simp
  rw [eq]
  change (b i).val + (0:T).val ∈ S
  simp

theorem det_degree (M : Matrix ι ι K[X]) (q : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ q) : M.det.natDegree ≤ q * Fintype.card ι := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have t := sum_le_sum (s := univ) (fun j _ => h (σ j) j)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at t
  exact t

theorem det_vanish (M : Matrix ι ι K[X]) (a : K) (I : Finset ι)
    (h : ∀ j ∈ I, ∀ i, (M i j).eval a = 0) :
    (X-C a)^I.card ∣ M.det := by
  rw [det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have d := prod_dvd_prod_of_dvd (s := I) (fun _ => X-C a) (fun j => M (σ j) j)
    (fun j hj => dvd_iff_isRoot.mpr (h j hj (σ j)))
  rw [prod_const] at d
  exact d.trans (prod_dvd_prod_of_subset _ _ _ (subset_univ _))

theorem multiplicity_rank (M : Matrix ι ι K[X]) (nz : M.det ≠ 0) (a : K) :
    Fintype.card ι - (M.map (evalRingHom a)).rank ≤ rootMultiplicity a M.det := by
  let A := M.map (evalRingHom a)
  let L := A.mulVecLin
  obtain ⟨b,I,sz,ker⟩ := aligned_basis (LinearMap.ker L)
  let P := (Pi.basisFun K ι).toMatrix b
  have nd : P.det ≠ 0 := by
    have h := (Pi.basisFun K ι).isUnit_det b
    rw [Basis.det_apply] at h
    exact h.ne_zero
  have dz : M.det * C P.det ≠ 0 := mul_ne_zero nz (C_ne_zero.mpr nd)
  have ev (j) (hj : j ∈ I) (i) : ((M * P.map C) i j).eval a = 0 := by
    have eq := congrFun (LinearMap.mem_ker.mp (ker j hj)) i
    change (A *ᵥ b j) i = 0 at eq
    simp only [Matrix.mul_apply,Matrix.map_apply,eval_finset_sum,eval_mul,eval_C,P,
      Basis.toMatrix_apply,Pi.basisFun_repr]
    exact eq
  have d := det_vanish _ a I ev
  have cm : (P.map C).det = C P.det := (RingHom.map_det C P).symm
  rw [det_mul,cm,← le_rootMultiplicity_iff dz,rootMultiplicity_mul dz,
    rootMultiplicity_C,add_zero,sz] at d
  have q := L.finrank_range_add_finrank_ker
  simp at q
  change Fintype.card ι - finrank K (LinearMap.range L) ≤ _
  omega

omit [Field K] in
theorem count_le_multiset [DecidableEq K] (s : Finset K) (m : Multiset K) :
    ∑ x ∈ s, m.count x ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.count_cons,Finset.sum_add_distrib,Finset.sum_ite_eq',Multiset.card_cons]
    split <;> omega

theorem polynomial_loss {β : Type*} (B : Finset β) (s : β → K)
    (inj : Set.InjOn s B) (M : Matrix ι ι K[X]) (nz : M.det ≠ 0)
    (q : ℕ) (h : ∀ i j, (M i j).natDegree ≤ q) :
    ∑ b ∈ B, (Fintype.card ι - (M.map (evalRingHom (s b))).rank) ≤ q * Fintype.card ι := by
  classical
  have p := count_le_multiset (B.image s) M.det.roots
  rw [sum_image inj] at p
  simp only [count_roots] at p
  exact (sum_le_sum (fun b _ => multiplicity_rank M nz (s b))).trans
    (p.trans ((card_roots' _).trans (det_degree M q h)))

end
end Erasure
