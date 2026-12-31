import Small23Target

noncomputable section
open Module LinearMap F21
open scoped Finset Classical
namespace F23

variable {k : ℕ}

private theorem avoidTwo (hk : 0 < k) (H : Fin (2*k) → Fin k → ℝ)
    (fs : fullSpark21 (K := ℝ) k H)
    (f g : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (x y : Fin k → ℝ) (hx : f x ≠ 0) (hy : g y ≠ 0) :
    ∃ i, f (H i) ≠ 0 ∧ g (H i) ≠ 0 := by
  have sparse (l : (Fin k → ℝ) →ₗ[ℝ] ℝ) (u : Fin k → ℝ) (hu : l u ≠ 0) :
      #{i | l (H i) = 0} < k := by
    by_contra! h
    obtain ⟨s, sub, c⟩ := Finset.exists_subset_card_eq h
    letI : Nonempty ↥s := (Finset.card_pos.mp (c.symm ▸ hk)).to_subtype
    have top := (fs s c.le).span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_coe, c, finrank_pi, Fintype.card_fin])
    have z : Submodule.span ℝ (Set.range (fun i : s => H i)) ≤ ker l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_ker.mpr (Finset.mem_filter.mp (sub i.property)).2
    rw [top] at z
    exact hu (mem_ker.mp (z (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ (Fin k → ℝ)))))
  by_contra! h
  let s := Finset.univ.filter (fun i => f (H i) = 0)
  let t := Finset.univ.filter (fun i => g (H i) = 0)
  have cover : Finset.univ ⊆ s ∪ t := by
    intro i hi
    by_cases z : f (H i) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h i z⟩)
  have b := (Finset.card_le_card cover).trans (Finset.card_union_le s t)
  rw [Finset.card_univ, Fintype.card_fin] at b
  have bs : #s < k := sparse f x hx
  have bt : #t < k := sparse g y hy
  omega

private theorem scalarGram (x y z a b c : ℝ) (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (r : b*x + c*y = 0) (s : a*x + c*z = 0) (t : a*y + b*z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c * (2*y*z) = 0 := calc
    _ = z * (b*x+c*y) + y * (a*x+c*z) - x * (a*y+b*z) := by ring
    _ = 0 := by rw [r,s,t]; simp
  have h := (mul_eq_zero.mp hc).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero ny) nz)
  rw [h,zero_mul,add_zero] at r s
  exact ⟨(mul_eq_zero.mp s).resolve_right nx,(mul_eq_zero.mp r).resolve_right nx,h⟩

/-- Three mutually nonorthogonal null probes have a nonsingular Gram
matrix. The same argument admits arbitrary degeneracy on the complement. -/
private theorem gramBound (q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (sym : ∀ x y, q x y = q y x) (a b c : Fin k → ℝ)
    (aa : q a a = 0) (bb : q b b = 0) (cc : q c c = 0)
    (ab : q a b ≠ 0) (ac : q a c ≠ 0) (bc : q b c ≠ 0) :
    3 ≤ finrank ℝ (range q) := by
  let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] range q :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q.rangeRestrict a)).coprod
      (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q.rangeRestrict b)).coprod
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q.rangeRestrict c)))
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y,z⟩ h
    have rel : x • q a + (y • q b + z • q c) = 0 := congrArg Subtype.val h
    have eq (v : Fin k → ℝ) : x * q a v + (y * q b v + z * q c v) = 0 :=
      DFunLike.congr_fun rel v
    have A := eq a
    have B := eq b
    have C := eq c
    rw [aa,sym b a,sym c a,mul_zero,zero_add] at A
    rw [bb,sym c b,mul_zero,zero_add] at B
    rw [cc,mul_zero,add_zero] at C
    obtain ⟨rfl,rfl,rfl⟩ := scalarGram _ _ _ x y z ab ac bc A B C
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_prod,finrank_self] at h
  exact h

theorem smallClaim : SmallClaim := by
  intro k hk H hi q sym diag nz
  push_neg at nz
  obtain ⟨v,w,hvw⟩ := nz
  have avoid := avoidTwo hk H (sparkArrayClaim H hi)
  obtain ⟨i,hvi,_⟩ := avoid (q v) (q v) w w hvw hvw
  have hiv : q (H i) v ≠ 0 := by rw [sym]; exact hvi
  obtain ⟨j,hij,_⟩ := avoid (q (H i)) (q (H i)) v v hiv hiv
  have hji : q (H j) (H i) ≠ 0 := by rw [sym]; exact hij
  obtain ⟨l,hil,hjl⟩ := avoid (q (H i)) (q (H j)) (H j) (H i) hij hji
  exact gramBound q sym _ _ _ (diag i) (diag j) (diag l) hij hil hjl

end F23
