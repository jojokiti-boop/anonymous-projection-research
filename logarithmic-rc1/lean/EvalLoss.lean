import Loss

/-!
A projection onto coordinates of a basis at a point of maximal rank
replaces selection of a maximal minor.
-/

namespace Erasure
noncomputable section
open Matrix Polynomial Module Finset

variable {K ι β : Type*} [Field K] [Fintype ι]

theorem eval_loss (B : Finset β) (s : β → K) (inj : Set.InjOn s B)
    (V : K → Submodule K (ι → K)) (z : K) (q : ℕ)
    (lift : ∀ x ∈ V z, ∃ p : ι → K[X], (∀ i, (p i).natDegree ≤ q) ∧
      (fun i => (p i).eval z) = x ∧ ∀ u, (fun i => (p i).eval u) ∈ V u) :
    ∑ t ∈ B, (finrank K (V z) - finrank K (V (s t))) ≤ q * finrank K (V z) := by
  classical
  let r := finrank K (V z)
  let b := finBasis K (V z)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  choose p deg hz mem using fun j : Fin r => lift (b j).val (b j).property
  let A := LinearMap.toMatrix' L
  let M : Matrix (Fin r) (Fin r) K[X] := Matrix.of
    (fun i j => ∑ v, C (A i v)*p j v)
  have low (i j) : (M i j).natDegree ≤ q :=
    natDegree_sum_le_of_forall_le _ _ (fun v _ => (natDegree_C_mul_le _ _).trans (deg j v))
  have col (u : K) (j) : (M.map (evalRingHom u)).col j = L (fun i => (p j i).eval u) := by
    rw [← LinearMap.toMatrix'_mulVec]
    funext i
    change (∑ v, C (A i v) * p j v).eval u = ∑ v, A i v * (p j v).eval u
    simp only [eval_finset_sum,eval_mul,eval_C]
  have ident : M.map (evalRingHom z) = 1 := by
    ext i j
    change (M.map (evalRingHom z)).col j i = _
    rw [col,hz]
    change (L.comp (V z).subtype) (b j) i = _
    rw [hL,LinearEquiv.coe_coe,Basis.equivFun_self,Matrix.one_apply]
    simp [eq_comm]
  have nz : M.det ≠ 0 := by
    intro eq
    have p := RingHom.map_det (evalRingHom z) M
    rw [eq,map_zero] at p
    change 0 = (M.map (evalRingHom z)).det at p
    rw [ident,det_one] at p
    exact zero_ne_one p
  have bound (u : K) : (M.map (evalRingHom u)).rank ≤ finrank K (V u) := by
    rw [rank_eq_finrank_span_cols]
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le L (V u))
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,mem j u,(col u j).symm⟩
  have a := polynomial_loss B s inj M nz q low
  rw [Fintype.card_fin] at a
  exact (sum_le_sum (fun t _ => Nat.sub_le_sub_left (bound (s t)) r)).trans a

end
end Erasure
