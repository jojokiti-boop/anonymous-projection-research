import OpenTarget
open LinearMap Module F18
namespace F19

theorem openClaim : OpenClaim := by
  intro K V E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C
  let P := family (V := V) C
  obtain ⟨a,R,h⟩ := @chartClaim K (V →ₗ[K] E) (I → W) (I → V) _ _ _ _ _ _ _ _ P
  refine ⟨a,R,h,?_⟩
  intro H hd A w ha hw sat
  exact incClaim C H (h.2.2 H hd).1 A w ha hw sat

/-- The scalar-stabilizer argument is adapted from F18 Four.lean.
Here the fifth column need not be normalized. -/
theorem openFourClaim : OpenFourClaim := by
  classical
  intro K V E W _ _ _ _ _ _ _ _ _ _ _ _ C
  obtain ⟨a,R,ha,ctrl⟩ := @openClaim K V E W (Fin 8) _ _ _ _ _ _ _ _ _ _ _ _ _ C
  refine ⟨a,R,ha,?_⟩
  intro H hd A w hA hw sat h0 frame
  obtain ⟨e,lines,p,hp,extra⟩ := frame
  obtain ⟨f,_,eq,ev⟩ := ctrl H hd A w hA hw sat
  let L := slice C A
  let P := trivialChanges C A H
  let z : (V →ₗ[K] V) × (∀ i, L i) :=
    (LinearMap.id,fun i => ⟨-H i,Submodule.neg_mem _ (show H i ∈ L i from hA i)⟩)
  have nz : z ≠ 0 := by
    intro hz
    apply h0 p
    exact congrArg (fun t : (V →ₗ[K] V) × (∀ i, L i) => t.1 (H p)) hz
  have kn : ker P = Submodule.span K {z} := by
    apply le_antisymm
    · rintro ⟨X,l⟩ h
      have t (i) : (l i).val = -X (H i) := eq_neg_of_add_eq_zero_right (congrFun (mem_ker.mp h) i)
      have good (i) : X (H i) ∈ L i := by
        have k := (l i).property
        rw [t] at k
        exact (Submodule.neg_mem_iff _).mp k
      obtain ⟨c,hc⟩ := extra _ (good p)
      have diag (j) : ∃ u : K, X (e j) = u • e j := by
        obtain ⟨i,hi,line⟩ := lines j
        rw [← hi]
        exact line _ (good i)
      choose u hu using diag
      have xe : c • (LinearMap.id : V →ₗ[K] V) = X := by
        apply e.ext
        intro j
        have h := congrArg (e.coord j) hc
        conv_lhs at h => rw [← e.sum_repr (H p)]
        simp only [map_sum, map_smul, hu, Basis.coord_apply, Basis.repr_self_apply, smul_eq_mul] at h
        simp [mul_ite] at h
        have uc : u j = c := by
          apply mul_left_cancel₀ (hp j)
          exact h.trans (mul_comm _ _)
        rw [hu,uc]
        rfl
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c,Prod.ext xe ?_⟩
      funext i
      apply Subtype.ext
      change c • (-H i) = (l i).val
      rw [t,← xe,smul_neg]
      rfl
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = z)
      apply mem_ker.mpr
      funext i
      exact add_neg_cancel (H i)
  have four : finrank K V = 4 := finrank_eq_card_basis e
  have sixteen : finrank K (V →ₗ[K] V) = 16 := by
    have h := (e.constr (M' := V) K).finrank_eq
    rw [← h,finrank_pi_fintype]
    simp [four]
  have big : finrank K (Fin 8 → V) = 32 := by
    rw [finrank_pi_fintype]
    simp [four]
  have h := f.finrank_range_add_finrank_ker
  rw [eq,big] at h
  have b := P.finrank_range_add_finrank_ker
  rw [kn,finrank_span_singleton nz,finrank_prod,sixteen,finrank_pi_fintype] at b
  obtain ⟨d,hd'⟩ := ev
  unfold P at b
  dsimp only
  omega
end F19
