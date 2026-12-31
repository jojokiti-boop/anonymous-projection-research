import Regroup24Target
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

open Submodule
private def fst24 (i j : Fin 4) : Fin 3 :=
  ![![0,1,0,1], ![1,2,1,2], ![0,1,0,1], ![1,2,1,2]] i j
private def snd24 (i j : Fin 4) : Fin 3 :=
  ![![0,0,1,1], ![0,0,1,1], ![1,1,2,2], ![1,1,2,2]] i j

private theorem shuffle24 (u v : ℝ) (i j : Fin 4) :
    sq24 u (fst24 i j) * sq24 v (snd24 i j) = segrePt u v i * segrePt u v j := by
  fin_cases i <;> fin_cases j <;> simp [sq24,segrePt,fst24,snd24] <;> ring

private theorem expand24 (z : Fin 4 → ℝ) (p : Dual ℝ (Fin 4 → ℝ)) :
    ∑ j, p (Pi.single j 1) * z j = p z := by
  have h : (∑ i, z i • (Pi.single i 1 : Fin 4 → ℝ)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← h, map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

private def read24 {W : Type} [AddCommGroup W] [Module ℝ W]
    (L : Fin 4 → Fin 4 → W) :
    Dual ℝ W →ₗ[ℝ] (Dual ℝ (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) where
  toFun a := {
    toFun := fun p i => ∑ j, p (Pi.single j 1) * a (L i j)
    map_add' := by intro p q; funext i; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c p; funext i; simp [Finset.mul_sum,mul_assoc] }
  map_add' := by
    intro a b
    apply LinearMap.ext; intro p; funext i
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    apply LinearMap.ext; intro p; funext i
    simp [Finset.mul_sum,mul_left_comm]

set_option maxHeartbeats 800000 in
theorem regroupClaim : RegroupClaim := by
  intro I X Y _ _ _ _ _ x y e f u v c d h g s cn dn
  let E := pairedEval24 x y
  let C (i : Fin 3) : X →ₗ[ℝ] ℝ := (LinearMap.proj i).comp e.toLinearMap
  let D (i : Fin 3) : Y →ₗ[ℝ] ℝ := (LinearMap.proj i).comp f.toLinearMap
  let L (i j : Fin 4) := E.rangeRestrict ((C (fst24 i j)).smulRight (D (snd24 i j)))
  let T := read24 L
  have sub : span ℝ (Set.range (fun i : s => sqSegre (segrePt (u i) (v i)))) ≤ range T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    let a : Dual ℝ (range E) := (c i * d i)⁻¹ • (LinearMap.proj (i:I)).comp (range E).subtype
    let z := segrePt (u i) (v i)
    have r (l j) : a (L l j) = z l * z j := by
      change (c i * d i)⁻¹ * (e (x i) (fst24 l j) * f (y i) (snd24 l j)) = _
      rw [h,g,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,
        inv_mul_cancel_left₀ (mul_ne_zero (cn i i.property) (dn i i.property))]
      exact shuffle24 _ _ _ _
    refine ⟨a,?_⟩
    apply LinearMap.ext; intro p; funext l
    change ∑ j, p (Pi.single j 1) * a (L l j) = p z * z l
    conv_rhs => rw [← expand24 z p,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [r]
    ring
  apply (finrank_mono sub).trans
  exact T.finrank_range_le.trans (by rw [Subspace.dual_finrank_eq])
end F24
