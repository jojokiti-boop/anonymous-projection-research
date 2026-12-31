import PolyRank22Target
open Module LinearMap Submodule
open scoped Classical
noncomputable section
namespace F22

/- General polynomial rank version of the column elimination in F21.Max21. -/
private theorem prSplit {I U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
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

private theorem prCompare {D I J : Type} [Fintype J]
    (H L : D → ℝ) (hi : Function.Injective (val22 H))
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
        exact fun eq => ne (by rw [hi (eq.trans (map_zero _).symm),map_zero])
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
      rw [prSplit (x L) f a ne] at bound ⊢
      rw [prSplit (x H) f a ne']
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

theorem polyRankClaim : PolyRankClaim := by
  intro D I J _ _ L hp a ha b
  let e := Pi.basisFun ℝ I
  let x (T : D → ℝ) := (L T) ∘ e
  have eq (T : D → ℝ) : range (L T) = span ℝ (Set.range (x T)) := by
    unfold x
    rw [Set.range_comp,← Submodule.map_span,e.span_eq,Submodule.map_top]
  rw [eq,eq]
  refine prCompare a b ha _ x ?_ le_rfl
  intro i j
  simp only [x,Function.comp_apply,e,Pi.basisFun_apply]
  exact hp i j

private theorem prEval {D I : Type} [Fintype I] (G : (D → ℝ) → I → I → ℝ)
    (hg : chart22 G) (j : I) :
    poly22 (fun x : D ⊕ I → ℝ => eval22 G (x ∘ Sum.inl) (x ∘ Sum.inr) j) := by
  have hg' (i) : ∃ p, ∀ h, G h i j = val22 h p := hg i j
  choose p hp using hg'
  refine ⟨∑ i, MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (p i),?_⟩
  intro x
  simp only [eval22,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    hp,val22,map_sum,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename]

private theorem prRead {I U B : Type} [Fintype I]
    (f : (I → ℝ) →ₗ[ℝ] (U → ℝ) →ₗ[ℝ] (B → ℝ))
    (v : I → ℝ) (u : U → ℝ) (b : B) :
    f v u b = ∑ i, v i * f (Pi.single i 1) u b := by
  have e : (∑ i, v i • (Pi.single i 1 : I → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [←e]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem readRankClaim : ReadRankClaim := by
  intro D I U B _ _ _ G hg f hf a t hi b y hy
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  change eval22 G b v = y at hv
  let M (x : D ⊕ I → ℝ) := f (eval22 G (x ∘ Sum.inl) (x ∘ Sum.inr))
  have hp : matPoly22 M := by
    intro j l
    have ev (i) : ∃ p, ∀ x : D ⊕ I → ℝ, eval22 G (x ∘ Sum.inl) (x ∘ Sum.inr) i =
        val22 x p := prEval G hg i
    choose p ep using ev
    choose q eq using fun i => hf i j l
    refine ⟨∑ i, p i * MvPolynomial.C (q i),?_⟩
    intro x
    change f (eval22 G (x ∘ Sum.inl) (x ∘ Sum.inr)) (Pi.single j 1) l = _
    rw [prRead]
    simp only [ep,eq,val22,map_sum,map_mul,MvPolynomial.eval₂Hom_C]
    rfl
  rw [←hv]
  exact polyRankClaim M hp (joint22 a t) hi (joint22 b v)

end F22
