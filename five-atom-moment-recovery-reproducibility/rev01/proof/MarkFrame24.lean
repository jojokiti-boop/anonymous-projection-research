import MarkFrame24Target
import Param24

noncomputable section
open Module LinearMap
namespace F24
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- A null vector in the span of two null vectors must be proportional to
one of them. In the dependent case the same implication remains true. -/
private theorem twoMarks24 (dim : finrank ℝ X = 3) (q : X ≃ₗ[ℝ] Dual ℝ X)
    (sym : ∀ u v, q u v = q v u) (u v w : X) (nu : u ≠ 0) (nv : v ≠ 0)
    (uu : q u u = 0) (vv : q v v = 0) (ww : q w w = 0)
    (a b : ℝ) (hw : a • u + b • v = w) :
    (∃ t : ℝ, w = t • u) ∨ (∃ t : ℝ, w = t • v) := by
  rw [← nullPairClaim dim q sym u w nu uu ww, ← nullPairClaim dim q sym v w nv vv ww]
  have e : q w w = a * (q u w) + a * (q u w) := by
    rw [← hw]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      uu,vv,sym v u]
    ring
  rw [ww] at e
  rcases mul_eq_zero.mp (add_self_eq_zero.mp e.symm) with h|h
  · right
    rw [← hw,h,zero_smul,zero_add,map_smul,vv,smul_zero]
  · exact Or.inl h

/-- For a null basis, a null vector with one coordinate zero must lie
on one of the three coordinate lines. -/
private theorem missingMark24 (dim : finrank ℝ X = 3) (q : X ≃ₗ[ℝ] Dual ℝ X)
    (sym : ∀ u v, q u v = q v u) (e : Basis (Fin 3) ℝ X)
    (he : ∀ j, q (e j) (e j) = 0) (w : X) (ww : q w w = 0)
    (j : Fin 3) (hj : e.coord j w = 0) :
    ∃ (i : Fin 3) (t : ℝ), w = t • e i := by
  have h (i l : Fin 3) (a b : ℝ) (hw : a • e i + b • e l = w) :
      ∃ (r : Fin 3) (t : ℝ), w = t • e r := by
    rcases twoMarks24 dim q sym _ _ _ (e.ne_zero i) (e.ne_zero l) (he i) (he l) ww a b hw
      with f|f
    · exact ⟨i,f⟩
    · exact ⟨l,f⟩
  have eq := e.sum_repr w
  rw [Fin.sum_univ_three] at eq
  rw [Basis.coord_apply] at hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · rw [hj,zero_smul,zero_add] at eq
    exact h 1 2 _ _ eq
  · rw [hj,zero_smul,add_zero] at eq
    exact h 0 2 _ _ eq
  · rw [hj,zero_smul,add_zero] at eq
    exact h 0 1 _ _ eq

theorem markFrameClaim : MarkFrameClaim := by
  classical
  intro I X _ _ _ _ dim q sym x sp diag s eight nz distinct
  obtain ⟨f,p,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  have cnt : finrank ℝ (Submodule.span ℝ (Set.range x)) = 3 := by rw [sp,finrank_top,dim]
  let a := (finCongr cnt).symm
  let h := ind.comp a a.injective
  have size : Fintype.card (Fin 3) = finrank ℝ X := by rw [Fintype.card_fin,dim]
  let e := basisOfLinearIndependentOfCardEqFinrank h size
  have pos (j) : ∃ i, x i = e j := by
    rw [show e j = f (a j) from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h size) j]
    exact p (a j)
  have he (j) : q (e j) (e j) = 0 := by
    obtain ⟨i,hi⟩ := pos j
    rw [← hi,diag]
  refine ⟨e,pos,?_⟩
  by_contra! bad
  have lines (i : s) : ∃ (j : Fin 3) (t : ℝ), x i = t • e j := by
    obtain ⟨j,hj⟩ := bad i
    exact missingMark24 dim q sym e he _ (diag i) j hj
  choose j t ht using lines
  have inj : Function.Injective j := by
    intro i l eq
    have ne : t l ≠ 0 := by
      intro z
      exact nz l l.property (by rw [ht l,z,zero_smul])
    apply Subtype.ext
    apply distinct i i.property l l.property (t i / t l)
    rw [ht i,ht l,eq,smul_smul,div_mul_cancel₀ _ ne]
  have count := Fintype.card_le_of_injective j inj
  rw [Fintype.card_coe,Fintype.card_fin] at count
  omega

end F24
