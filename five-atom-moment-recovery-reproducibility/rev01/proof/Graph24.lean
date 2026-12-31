import Regroup24
open Module LinearMap F21
open scoped Classical
noncomputable section
namespace F24

-- The symmetric-square action of the fractional map on the second
-- parameter. It is polynomial, so it remains valid at a vanishing
-- denominator. Its first column witnesses nonvanishing.
private def lift24 (a b c d : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![b^2*z 0 + 2*b*d*z 1 + d^2*z 2,
    -(a*b*z 0 + (a*d+b*c)*z 1 + c*d*z 2),
    a^2*z 0 + 2*a*c*z 1 + c^2*z 2]
  map_add' := by intro z w; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro r z; funext i; fin_cases i <;> simp <;> ring

private theorem liftApply24 (a b c d u v : ℝ)
    (rel : a+b*u+c*v+d*(u*v) = 0) :
    lift24 a b c d (sq24 v) = (b+d*v)^2 • sq24 u := by
  have h : a+c*v = -(b+d*v)*u := by
    linear_combination rel
  funext i
  fin_cases i <;> simp [lift24,sq24]
  · ring
  · linear_combination -(b+d*v)*h
  · linear_combination (a+c*v - u*(b+d*v))*h

private theorem liftNZ24 (a b c d : ℝ) (det : a*d ≠ b*c) :
    lift24 a b c d (sq24 0) ≠ 0 := by
  intro h
  have hb := congrFun h 0
  have ha := congrFun h 2
  simp [lift24,sq24] at hb ha
  exact det (by rw [hb,ha,zero_mul,zero_mul])

section
variable {I X Y : Type} [Fintype I] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private theorem zeroSum24 (x : I → X) (y : I → Y)
    (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (f : Y ≃ₗ[ℝ] (Fin 3 → ℝ)) (u v r t : I → ℝ)
    (hx : ∀ i, e (x i) = r i • sq24 (u i)) (hy : ∀ i, f (y i) = t i • sq24 (v i))
    (sum : ∀ b : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ, ∑ i, b (x i) (y i) = 0) (a b c d : ℝ) :
    ∑ i, r i * t i * (a + b*u i + c*v i + d*(u i*v i)) = 0 := by
  let C (i : Fin 3) : X →ₗ[ℝ] ℝ := (LinearMap.proj i).comp e.toLinearMap
  let D (i : Fin 3) : Y →ₗ[ℝ] ℝ := (LinearMap.proj i).comp f.toLinearMap
  let B := (C 0).smulRight (a • D 0 + c • D 1) + (C 1).smulRight (b • D 0 + d • D 1)
  refine Eq.trans ?_ (sum B)
  apply Finset.sum_congr rfl
  intro i _
  change _ = e (x i) 0 * (a * f (y i) 0 + c * f (y i) 1) +
    e (x i) 1 * (b * f (y i) 0 + d * f (y i) 1)
  rw [hx,hy]
  simp [sq24]
  ring

-- On the full label set the weighted sum removes a possible lone
-- exception. Without full coverage we use only the zero-exception case.
private theorem noException24 (r t w : I → ℝ) (s : Finset I)
    (hr : ∀ i ∈ s, r i ≠ 0) (ht : ∀ i ∈ s, t i ≠ 0)
    (sum : ∑ i, r i * t i * w i = 0)
    (budget : ℕ) (small : budget ≤ 6) (cover : budget = 6 → s = Finset.univ)
    (exc : 5 + (Finset.univ.filter (fun i : ↥s => w i ≠ 0)).card ≤ budget) :
    ∀ i ∈ s, w i = 0 := by
  intro i hi
  by_contra bad
  let z := Finset.univ.filter (fun j : ↥s => w j ≠ 0)
  have inZ : (⟨i,hi⟩ : ↥s) ∈ z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
  have pos : 0 < z.card := Finset.card_pos.mpr ⟨_,inZ⟩
  change 5 + z.card ≤ budget at exc
  have all := cover (by omega)
  have thin : z.card ≤ 1 := by omega
  have rest (j : I) (hj : j ∈ Finset.univ) (hji : j ≠ i) :
      r j * t j * w j = 0 := by
    have hj' : j ∈ s := all.symm ▸ hj
    have hz : w j = 0 := by
      by_contra nw
      have hzj : (⟨j,hj'⟩ : ↥s) ∈ z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nw⟩
      exact hji (congrArg Subtype.val (Finset.card_le_one_iff.mp thin hzj inZ))
    rw [hz,mul_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) rest] at sum
  exact mul_ne_zero (mul_ne_zero (hr i hi) (ht i hi)) bad sum
end

set_option maxHeartbeats 900000 in
theorem graphClaim : GraphClaim := by
  intro I X Y _ _ _ _ _ x y e f u v r t hx hy vanish synch sum noGraph s size active inj covers
  let R := finrank ℝ (range (pairedEval24 x y))
  change 6 ≤ R ∧ (s = Finset.univ → 7 ≤ R)
  by_contra fail
  have small : R ≤ 6 := by
    by_contra! big
    exact fail ⟨by omega, fun _ => by omega⟩
  have full : R = 6 → s = Finset.univ := by
    intro h
    by_contra ne
    exact fail ⟨by omega, fun hs => (ne hs).elim⟩
  have rn (i) (hi : x i ≠ 0) : r i ≠ 0 := by
    intro zero
    exact hi (e.injective (by rw [hx,zero,zero_smul,map_zero]))
  have hr (i) (hi : i ∈ s) := rn i (active i hi)
  have ht (i) (hi : i ∈ s) : t i ≠ 0 := by
    intro zero
    exact active i hi ((vanish i).mpr (f.injective (by rw [hy,zero,zero_smul,map_zero])))
  have bound := regroupClaim x y e f u v r t hx hy s hr ht
  have left : Function.Injective (fun i : ↥s => u i) :=
    fun i j h => Subtype.ext (inj i i.property j j.property h)
  have right : Function.Injective (fun i : ↥s => v i) := by
    intro i j h
    exact left ((synch i j (active i i.property) (active j j.property)).mpr h)
  obtain ⟨a,b,c,d,det,exc⟩ := conicClaim (fun i : ↥s => u i) (fun i : ↥s => v i)
    (by simpa using size) left right (bound.trans small)
  have van := noException24 r t (fun i => a + b*u i + c*v i + d*(u i*v i)) s hr ht
    (zeroSum24 x y e f u v r t hx hy sum a b c d) R small full (exc.trans bound)
  let N := lift24 a b c d
  let M := e.symm.toLinearMap.comp (N.comp f.toLinearMap)
  have me (z : Y) : e (M z) = N (f z) := e.apply_symm_apply _
  have rel (i) : ∃ scale : ℝ, M (y i) = scale • x i := by
    by_cases hi : x i = 0
    · exact ⟨0,by rw [(vanish i).mp hi,map_zero,zero_smul]⟩
    obtain ⟨j,hj,hu⟩ := covers i hi
    have hv := (synch i j hi (active j hj)).mp hu
    have eq : a+b*u i+c*v i+d*(u i*v i) = 0 := by rw [hu,hv]; exact van j hj
    refine ⟨(t i*(b+d*v i)^2)/(r i), e.injective ?_⟩
    rw [me,hy,map_smul,liftApply24 _ _ _ _ _ _ eq,map_smul,hx,
      smul_smul,smul_smul,div_mul_cancel₀ _ (rn i hi)]
  have zero := me (f.symm (sq24 0))
  rw [noGraph M rel,LinearMap.zero_apply,map_zero, f.apply_symm_apply] at zero
  exact liftNZ24 a b c d det zero.symm
end F24
