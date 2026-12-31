import ChartPair22Target

open Module LinearMap Submodule
open scoped Classical
noncomputable section
namespace F22

/- This simultaneous-chart proof adapts the two elementary pivot identities
of Generic20 and Max21. We only track the dimensions of the spans in the
domain. A pivot chosen at b also survives at the independent point a. -/
private theorem pairPivot {U I : Type} [AddCommGroup U] [Module ℝ U] (l : U →ₗ[ℝ] ℝ)
    (g : I → U) (a : I) (ok : l (g a) ≠ 0) (x : U) :
    (x ∈ span ℝ (Set.range g) ∧ l x = 0) ↔ x ∈ span ℝ
      (Set.range (fun i => l (g a) • g i - l (g i) • g a)) := by
  let f : U →ₗ[ℝ] U := l (g a) • LinearMap.id - l.smulRight (g a)
  change _ ↔ x ∈ span ℝ (Set.range (f ∘ g))
  rw [Set.range_comp, ← Submodule.map_span]
  have defn (y) : f y = l (g a) • y - l y • g a := rfl
  constructor
  · rintro ⟨h,e⟩
    refine ⟨(l (g a))⁻¹ • x,smul_mem _ _ h,?_⟩
    rw [map_smul,defn,e,zero_smul,sub_zero,inv_smul_smul₀ ok]
  · rintro ⟨y,h,rfl⟩
    rw [defn]
    exact ⟨sub_mem (smul_mem _ _ h) (smul_mem _ _ (subset_span (Set.mem_range_self a))),
      by simp [mul_comm]⟩

private theorem pairDrop {I U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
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

variable {D I J : Type} [Fintype I]

private theorem pairExpand (x : I → ℝ) :
    (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

private theorem pairApply (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (hl : matPoly22 L) (G : (D → ℝ) → I → I → ℝ) (hg : chart22 G)
    (p : I) (j : J) : poly22 (fun h => L h (G h p) j) := by
  have gp (i) : ∃ q, ∀ h, G h p i = val22 h q := hg p i
  have lp (i) : ∃ q, ∀ h, L h (Pi.single i 1) j = val22 h q := hl i j
  choose x ex using gp
  choose y ey using lp
  refine ⟨∑ i, x i * y i, fun h => ?_⟩
  change L h (G h p) j = _
  conv_lhs => rw [←pairExpand (G h p)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ex,ey,map_mul]

set_option maxHeartbeats 700000 in
private theorem sharedGenerators (L : (D → ℝ) → (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (hl : matPoly22 L) (a b : D → ℝ) (ha : Function.Injective (val22 a))
    (same : finrank ℝ (ker (L a)) = finrank ℝ (ker (L b)))
    (n : ℕ) (G : (D → ℝ) → I → I → ℝ) (hg : chart22 G)
    (inclA : ker (L a) ≤ span ℝ (Set.range (G a)))
    (inclB : ker (L b) ≤ span ℝ (Set.range (G b)))
    (dimA : finrank ℝ (span ℝ (Set.range (G a))) = n)
    (dimB : finrank ℝ (span ℝ (Set.range (G b))) = n) :
    ∃ G, chart22 G ∧ span ℝ (Set.range (G a)) = ker (L a) ∧
      span ℝ (Set.range (G b)) = ker (L b) := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases nz : ∃ p j, L b (G b p) j ≠ 0
    · obtain ⟨p,j,nonzero⟩ := nz
      let l (h : D → ℝ) := (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).comp (L h)
      have ez (i : I) : ∃ P, ∀ h, l h (G h i) = val22 h P := pairApply L hl G hg i j
      obtain ⟨P,hP⟩ := ez p
      have nonzeroA : l a (G a p) ≠ 0 := by
        change l b (G b p) ≠ 0 at nonzero
        rw [hP] at nonzero ⊢
        exact fun eq => nonzero (by rw [ha (eq.trans (map_zero _).symm),map_zero])
      let F (h : D → ℝ) (i : I) := l h (G h p) • G h i - l h (G h i) • G h p
      have pf : chart22 F := by
        intro i t
        obtain ⟨Q,hQ⟩ := hg i t
        obtain ⟨R,hR⟩ := ez i
        obtain ⟨S,hS⟩ := hg p t
        dsimp only at hQ hS
        refine ⟨P*Q-R*S,fun h => ?_⟩
        change l h (G h p) * G h i t - l h (G h i) * G h p t = _
        rw [hP,hQ,hR,hS,map_sub,map_mul,map_mul]
      have step (h : D → ℝ) (ok : l h (G h p) ≠ 0)
          (inc : ker (L h) ≤ span ℝ (Set.range (G h)))
          (dim : finrank ℝ (span ℝ (Set.range (G h))) = n) :
          ker (L h) ≤ span ℝ (Set.range (F h)) ∧
          n = finrank ℝ (span ℝ (Set.range (F h))) + 1 := by
        refine ⟨?_,dim.symm.trans (pairDrop (G h) (l h) p ok)⟩
        intro x hx
        exact (pairPivot (l h) (G h) p ok x).mp ⟨inc hx,congrFun (mem_ker.mp hx) j⟩
      obtain ⟨ia,da⟩ := step a nonzeroA inclA dimA
      obtain ⟨ib,db⟩ := step b nonzero inclB dimB
      exact ih (n-1) (by omega) F pf ia ib (by omega) (by omega)
    · push_neg at nz
      have eb : span ℝ (Set.range (G b)) = ker (L b) := by
        refine le_antisymm (span_le.mpr ?_) inclB
        rintro _ ⟨i,rfl⟩
        exact mem_ker.mpr (funext (nz i))
      refine ⟨G,hg,Eq.symm (Submodule.eq_of_le_of_finrank_eq inclA ?_),eb⟩
      rw [same,←eb,dimA,dimB]

theorem chartPairClaim : ChartPairClaim := by
  intro D I J _ _ L hl a b ha ma mb
  have same : finrank ℝ (ker (L a)) = finrank ℝ (ker (L b)) := by
    have d := (L a).finrank_range_add_finrank_ker
    rw [le_antisymm (mb a) (ma b)] at d
    exact Nat.add_left_cancel (d.trans (L b).finrank_range_add_finrank_ker.symm)
  let G (_ : D → ℝ) (i : I) := (Pi.single i 1 : I → ℝ)
  have hg : chart22 G := by
    intro i j
    refine ⟨MvPolynomial.C (if j=i then 1 else 0),fun h => ?_⟩
    simp [val22,G,Pi.single_apply,apply_ite]
  have inc (h : D → ℝ) : ker (L h) ≤ span ℝ (Set.range (G h)) := by
    intro x _
    rw [← pairExpand x]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))
  exact sharedGenerators L hl a b ha same _ G hg (inc a) (inc b) rfl rfl

end F22
