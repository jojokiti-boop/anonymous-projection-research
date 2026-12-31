import Match23Target
open Module LinearMap Submodule F22
open scoped Classical
noncomputable section
namespace F23

-- Column elimination adapted from PolyRank22. It suffices to preserve
-- polynomial zeroes. Neither evaluation has to be injective.
private theorem pivotPair23 {I U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (g : I → U) (l : U →ₗ[ℝ] ℝ) (a : I) (ok : l (g a) ≠ 0) :
    finrank ℝ (span ℝ (Set.range g)) =
    finrank ℝ (span ℝ (Set.range (fun i => l (g a) • g i - l (g i) • g a))) + 1 := by
  let t := span ℝ (Set.range (fun i => l (g a) • g i - l (g i) • g a))
  have ng : g a ≠ 0 := fun e => ok (by rw [e,map_zero])
  have kill : t ≤ ker l := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [mem_ker,mul_comm]
  have dis : Disjoint t (span ℝ {g a}) :=
    (disjoint_span_singleton' ng).mpr (fun h => ok (mem_ker.mp (kill h)))
  have eq : t ⊔ span ℝ {g a} = span ℝ (Set.range g) := by
    apply le_antisymm
    · apply sup_le _ ((span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self a)))
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact sub_mem (smul_mem _ _ (subset_span (Set.mem_range_self i)))
        (smul_mem _ _ (subset_span (Set.mem_range_self a)))
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      have mem : l (g a) • g i - l (g i) • g a ∈ t := subset_span (Set.mem_range_self i)
      have m' : l (g a) • g i ∈ t ⊔ span ℝ {g a} := by
        rw [← sub_add_cancel (l (g a) • g i) (l (g i) • g a)]
        exact add_mem (mem_sup_left mem)
          (mem_sup_right (smul_mem _ _ (subset_span (Set.mem_singleton _))))
      simpa [inv_smul_smul₀ ok] using smul_mem _ (l (g a))⁻¹ m'
  have h := finrank_sup_add_finrank_inf_eq t (span ℝ {g a})
  rw [eq,dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton ng] at h
  exact h

theorem comparePair23 {D I J : Type} [Fintype J]
    (H L : D → ℝ) (hi : ∀ p, val22 H p = 0 → val22 L p = 0)
    (n : ℕ) (x : (D → ℝ) → I → (J → ℝ))
    (pol : ∀ i j, ∃ p, ∀ T, x T i j = val22 T p)
    (bound : finrank ℝ (span ℝ (Set.range (x L))) ≤ n) :
    finrank ℝ (span ℝ (Set.range (x L))) ≤ finrank ℝ (span ℝ (Set.range (x H))) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases nz : ∃ i j, x L i j ≠ 0
    · obtain ⟨a,b,ne⟩ := nz
      let f : (J → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj b
      have ne' : f (x H a) ≠ 0 := by
        obtain ⟨p,h⟩ := pol a b
        change x H a b ≠ 0
        rw [h]
        rw [h] at ne
        exact fun eq => ne (hi p eq)
      let y (T : (D → ℝ)) (i : I) := f (x T a) • x T i - f (x T i) • x T a
      have py : ∀ i j, ∃ p, ∀ T, y T i j = val22 T p := by
        intro i j
        obtain ⟨p,hp⟩ := pol a b
        obtain ⟨q,hq⟩ := pol i j
        obtain ⟨r,hr⟩ := pol i b
        obtain ⟨s,hs⟩ := pol a j
        refine ⟨p*q-r*s,fun T => ?_⟩
        change x T a b * x T i j - x T i b * x T a j = _
        rw [hp,hq,hr,hs,map_sub,map_mul,map_mul]
      rw [pivotPair23 (x L) f a ne] at bound ⊢
      rw [pivotPair23 (x H) f a ne']
      exact Nat.succ_le_succ (ih y py (Nat.le_of_succ_le_succ bound))
    · push_neg at nz
      have vanish : span ℝ (Set.range (x L)) = ⊥ := by
        apply bot_unique
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        change x L i = 0
        exact funext fun j => nz i j
      rw [vanish,finrank_bot]
      exact Nat.zero_le _


theorem transferRank23 {D I J : Type} [Fintype J]
    (H L : D → ℝ) (hi : ∀ p, val22 H p = 0 ↔ val22 L p = 0)
    (x : (D → ℝ) → I → (J → ℝ))
    (pol : ∀ i j, ∃ p, ∀ T, x T i j = val22 T p) :
    finrank ℝ (span ℝ (Set.range (x H))) = finrank ℝ (span ℝ (Set.range (x L))) :=
  le_antisymm (comparePair23 L H (fun p => (hi p).mpr) _ x pol le_rfl)
    (comparePair23 H L (fun p => (hi p).mp) _ x pol le_rfl)

private theorem pullRows23 {I E : Type} [Fintype I]
    (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ)) (A : RMap I E) :
    finrank ℝ (range (pull23 b A)) =
    finrank ℝ (span ℝ (Set.range (fun i j : I =>
      b (A (Pi.single i 1)) (A (Pi.single j 1))))) := by
  let e := Pi.basisFun ℝ I
  let g := (e.constr (M' := ℝ) ℝ).symm
  have eq : (fun i j : I => b (A (Pi.single i 1)) (A (Pi.single j 1))) =
      (g.toLinearMap.comp (pull23 b A)) ∘ e := by
    funext i j
    change _ = g (pull23 b A (e i)) j
    rw [← Pi.basisFun_apply, ← Pi.basisFun_apply]
    rfl
  rw [eq, Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top,
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]

private theorem expansion23 {E : Type} [Fintype E]
    (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ)) (x y : E → ℝ) :
    b x y = ∑ i, ∑ j, x i * (y j * b (Pi.single i 1) (Pi.single j 1)) := by
  have h (w : E → ℝ) : (∑ i, w i • (Pi.single i 1 : E → ℝ)) = w := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [← h x, ← h y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem matchClaim : MatchClaim := by
  intro k E W _ _ C H J A B h b hb
  obtain ⟨_,_,_,_,_,_,_,hi,_⟩ := h
  rw [pullRows23, pullRows23]
  let x (T : (Fin (2*k) × Fin k) ⊕ (Fin k × E) → ℝ) (i j : Fin k) :=
    b (fun e => T (Sum.inr (i,e))) (fun e => T (Sum.inr (j,e)))
  refine transferRank23 _ _ hi x ?_
  intro i j
  choose r hr using hb
  refine ⟨∑ u, ∑ v, MvPolynomial.X (Sum.inr (i,u)) *
    (MvPolynomial.X (Sum.inr (j,v)) * MvPolynomial.C (r u v)),?_⟩
  intro T
  unfold x
  rw [expansion23]
  simp only [hr, val22, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
  rfl

end F23
