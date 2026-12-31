import Outside25Target
open Module LinearMap
open scoped Classical
noncomputable section
namespace F25

variable {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
  {x : Fin (2*k) → X} {L : Fin (2*k) → Submodule ℝ X} {q : X ≃ₗ[ℝ] Dual ℝ X}

private theorem avoid25 (side : Side25 k x L q)
    (A B : Submodule ℝ X) (a : finrank ℝ A < 4) (b : finrank ℝ B < 4) :
    ∃ i, x i ∉ A ∧ x i ∉ B := by
  by_contra! bad
  let s := Finset.univ.filter (fun i => x i ∈ A)
  let t := Finset.univ.filter (fun i => x i ∈ B)
  have all : Finset.univ ⊆ s ∪ t := by
    intro i hi
    by_cases h : x i ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,bad i h⟩)
  have size := (Finset.card_le_card all).trans (Finset.card_union_le s t)
  rw [Finset.card_univ, Fintype.card_fin] at size
  have sa : s.card + 4 ≤ finrank ℝ A + k := side.few A a
  have tb : t.card + 4 ≤ finrank ℝ B + k := side.few B b
  omega

private theorem polar25 (sym : ∀ a b, q a b = q b a)
    {a b : X} (ha : q a a = 0) (hb : q b b = 0)
    {c : ℝ} (hc : c ≠ 0) (h : q (b-c • a) (b-c • a) = 0) :
    q a b = 0 := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    sym b a, ha, hb, smul_zero, sub_zero, zero_sub] at h
  have hh : c • q a b + c • q a b = 0 := by
    rw [← neg_eq_zero,neg_add]
    rw [← sub_eq_add_neg]
    exact h
  exact (smul_eq_zero.mp (add_self_eq_zero.mp hh)).resolve_left hc

-- For a mixed null vector i = a + b with a in U and b in V, the
-- hyperplane a^⊥ contains U and both quotient classes of i among
-- mixed null vectors. Its construction uses neither affine coordinates
-- nor a preferred isomorphism between the two binary factors.
private theorem polarCover25 [FiniteDimensional ℝ X] (side : Side25 k x L q) {u v i : Fin (2*k)}
    (cp : IsCompl (L u) (L v)) (out : x i ∉ L v) :
    ∃ A : Submodule ℝ X, finrank ℝ A < 4 ∧ L u ≤ A ∧
      ∀ j, x j ∉ A → x j ∉ L v → ∀ c : ℝ,
        x j - c • x i ∉ L u ∧ x j - c • x i ∉ L v := by
  have null (l) : q (x l) (x l) = 0 := side.nul l _ (side.mem l) _ (side.mem l)
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp
    (show x i ∈ L u ⊔ L v by rw [cp.sup_eq_top]; exact Submodule.mem_top)
  have ne : a ≠ 0 := by
    intro h
    rw [h,zero_add] at eq
    exact out (eq ▸ hb)
  have aa := side.nul u _ ha _ ha
  have ai : q a (x i) = 0 := by
    apply polar25 side.sym aa (null i) (one_ne_zero : (1:ℝ) ≠ 0)
    rw [one_smul,← eq,add_sub_cancel_left]
    exact side.nul v _ hb _ hb
  have proper : ker (q a) < ⊤ := lt_top_iff_ne_top.mpr (fun h =>
    ne (q.injective ((ker_eq_top.mp h).trans (map_zero _).symm)))
  have bound := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top,side.dim] at bound
  have sub : L u ≤ ker (q a) := fun z hz => mem_ker.mpr (side.nul u _ ha _ hz)
  refine ⟨ker (q a),bound,sub,?_⟩
  intro j hj nj c
  constructor
  · intro bad
    exact hj ((ker (q a)).sub_mem_iff_left
      ((ker (q a)).smul_mem c (mem_ker.mpr ai)) |>.mp (sub bad))
  · intro bad
    have nc : c ≠ 0 := by
      intro h
      rw [h,zero_smul,sub_zero] at bad
      exact nj bad
    have y : x j - c • a ∈ L v := by
      rw [← eq,smul_add,← sub_sub] at bad
      exact ((L v).sub_mem_iff_left ((L v).smul_mem c hb)).mp bad
    exact hj (mem_ker.mpr (polar25 side.sym aa (null j) nc (side.nul v _ y _ y)))

private theorem swap25 (A : Submodule ℝ X) {x y : X} (h : x ∉ A)
    (hy : ∀ c : ℝ, y - c • x ∉ A) (r : ℝ) : x - r • y ∉ A := by
  intro bad
  by_cases hr : r = 0
  · rw [hr,zero_smul,sub_zero] at bad
    exact h bad
  have t := A.smul_mem (-r⁻¹) bad
  rw [neg_smul,smul_sub,inv_smul_smul₀ hr,neg_sub] at t
  exact hy _ t

private theorem tri25 (A : Submodule ℝ X) {i j l : Fin (2*k)}
    (hi : x i ∉ A) (hj : x j ∉ A)
    (a : ∀ c : ℝ, x j - c • x i ∉ A) (b : ∀ c : ℝ, x l - c • x i ∉ A)
    (d : ∀ c : ℝ, x l - c • x j ∉ A) :
    ∀ p t : Fin 3, ∀ c : ℝ, x (![i,j,l] p) - c • x (![i,j,l] t) ∈ A → p = t := by
  intro p t c h
  fin_cases p <;> fin_cases t
  · rfl
  · exact (swap25 A hi a c h).elim
  · exact (swap25 A hi b c h).elim
  · exact (a c h).elim
  · rfl
  · exact (swap25 A hj d c h).elim
  · exact (b c h).elim
  · exact (d c h).elim
  · rfl

theorem outsideClaim : OutsideClaim := by
  intro k X _ _ _ x L q side u v du dv dis
  have cp := (Submodule.isCompl_iff_disjoint (L u) (L v) (by rw [du,dv,side.dim])).mpr dis
  obtain ⟨i,iu,iv⟩ := avoid25 side (L u) (L v) (by omega) (by omega)
  obtain ⟨A,da,ua,pa⟩ := polarCover25 side cp iv
  obtain ⟨j,ja,jv⟩ := avoid25 side A (L v) da (by omega)
  have ju : x j ∉ L u := fun h => ja (ua h)
  obtain ⟨B,db,vb,pb⟩ := polarCover25 side cp.symm ju
  obtain ⟨l,la,lb⟩ := avoid25 side A B da db
  have lu : x l ∉ L u := fun h => la (ua h)
  have lv : x l ∉ L v := fun h => lb (vb h)
  refine ⟨![i,j,l],?_,tri25 (L u) iu ju (fun c => (pa j ja jv c).1)
    (fun c => (pa l la lv c).1) (fun c => (pb l lb lu c).2),
    tri25 (L v) iv jv (fun c => (pa j ja jv c).2)
    (fun c => (pa l la lv c).2) (fun c => (pb l lb lu c).1)⟩
  intro p
  fin_cases p
  · exact ⟨iu,iv⟩
  · exact ⟨ju,jv⟩
  · exact ⟨lu,lv⟩

end F25
