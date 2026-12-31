import Completion25Target
import Reflect25
import Quad25
import Sqrt25
open Module LinearMap
noncomputable section
namespace F25

set_option maxHeartbeats 1000000 in
theorem completionClaim : CompletionClaim := by
  intro I _ a b ha hb
  have pos (i) : 0 < ((a i / b i : ℚ) : ℝ) := Rat.cast_pos.mpr (div_pos (ha i) (hb i))
  choose r hr using fun i => sqrt25 _ (pos i)
  let K := IntermediateField.adjoin ℚ (Set.range r)
  obtain ⟨fd,div,cop⟩ := quadClaim r (fun i => ⟨a i / b i, by
    rw [hr]; simp⟩)
  refine ⟨K,⟨r,hr,rfl⟩,fd,div,cop,?_⟩
  intro V W _ _ _ _ p q e g op oq dp dq symmQ an J _ x y gram
  let t (i) : K := ⟨r i, IntermediateField.subset_adjoin ℚ (Set.range r) ⟨i,rfl⟩⟩
  have sq (i) : t i ^ 2 = (a i : K) / (b i : K) := by
    apply (algebraMap K ℝ).injective
    rw [map_pow,map_div₀,map_ratCast,map_ratCast,← Rat.cast_div]
    exact hr i
  have nb (i) : (b i : K) ≠ 0 := Rat.cast_ne_zero.mpr (hb i).ne'
  have nt (i) : t i ≠ 0 := by
    intro z
    have h := sq i
    rw [z,zero_pow (by decide : 2 ≠ 0)] at h
    exact div_ne_zero (Rat.cast_ne_zero.mpr (ha i).ne') (nb i) h.symm
  let w (i) := Units.mk0 (t i) (nt i)
  let f := e.equiv (g.unitsSMul w) (Equiv.refl I)
  have ef (i) : f (e i) = (t i) • g i := by
    unfold f
    rw [Basis.equiv_apply,Basis.unitsSMul_apply]
    rfl
  have h : q.compl₁₂ f.toLinearMap f.toLinearMap = p := by
    apply LinearMap.ext_basis e e
    intro i j
    change q (f (e i)) (f (e j)) = _
    rw [ef,ef,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    by_cases ij : i = j
    · subst j
      rw [dp,dq,← mul_assoc,← pow_two,sq,div_mul_cancel₀ _ (nb i)]
    · rw [op i j ij,oq i j ij,mul_zero,mul_zero]
  exact reflectClaim p q symmQ an f (fun u v => by
    change q.compl₁₂ f.toLinearMap f.toLinearMap u v = _
    rw [h]) x y gram
end F25
