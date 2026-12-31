import Reflect25Target
open Module LinearMap
noncomputable section
namespace F25

-- Match two vectors of equal length and fix pointwise the subspace
-- where both vectors induce the same linear functional.
private theorem stepReflect25 {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (q : W →ₗ[K] Dual K W) (sym : ∀ a b, q a b = q b a)
    (anis : ∀ a, q a a = 0 → a = 0) (a b : W) (same : q a a = q b b) :
    ∃ R : W ≃ₗ[K] W, (∀ x y, q (R x) (R y) = q x y) ∧ R a = b ∧
      ∀ z, q a z = q b z → R z = z := by
  by_cases eq : a = b
  · exact ⟨LinearEquiv.refl K W,fun _ _ => rfl,eq,fun _ _ => rfl⟩
  let w := a - b
  have nw : q w w ≠ 0 := fun h => eq (sub_eq_zero.mp (anis w h))
  let c := 2 / q w w
  have two : c * q w w = 2 := div_mul_cancel₀ _ nw
  let T : W →ₗ[K] W := LinearMap.id - (c • q w).smulRight w
  have act (x : W) : T x = x - (c * q w x) • w := rfl
  have rev (x) : q w (T x) = -q w x := by
    rw [act,map_sub,map_smul,smul_eq_mul,mul_right_comm c,two]
    ring
  have invol : Function.Involutive T := by
    intro x
    rw [act (T x),rev,mul_neg,neg_smul,sub_neg_eq_add,act,sub_add_cancel]
  have iso (x y) : q (T x) (T y) = q x y := by
    rw [act x,map_sub q,map_smul q,LinearMap.sub_apply,LinearMap.smul_apply,rev,act,
      map_sub,map_smul,sym x w,smul_eq_mul,smul_eq_mul]
    ring
  have norm : 2 * q w a = q w w := by
    change 2 * q (a-b) a = q (a-b) (a-b)
    rw [map_sub q,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,same,sym b a]
    ring
  have one : c * q w a = 1 := by
    unfold c
    rw [div_mul_eq_mul_div,norm,div_self nw]
  refine ⟨LinearEquiv.ofInvolutive T invol,iso,?_,?_⟩
  · change T a = b
    rw [act,one,one_smul,show w = a-b from rfl,sub_sub_cancel]
  · intro z hz
    have orth : q w z = 0 := by
      change q (a-b) z = 0
      rw [map_sub q,LinearMap.sub_apply,hz,sub_self]
    change T z = z
    rw [act,orth,mul_zero,zero_smul,sub_zero]

theorem reflectClaim : ReflectClaim := by
  classical
  intro K V W I _ _ _ _ _ _ p q sym anis f₀ iso x y gram
  have lift (s : Finset I) :
      ∃ f : V ≃ₗ[K] W, (∀ a b, q (f a) (f b) = p a b) ∧ ∀ i ∈ s, f (x i) = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f₀,iso,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨f,hf,done⟩ := ih
      obtain ⟨R,hr,matchi,keep⟩ := stepReflect25 q sym anis (f (x i)) (y i)
        ((hf _ _).trans (gram i i))
      refine ⟨f.trans R,fun a b => (hr _ _).trans (hf _ _),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact matchi
      · have h : q (f (x i)) (f (x j)) = q (y i) (f (x j)) := by
          rw [hf,gram,done j hj]
        exact (keep _ h).trans (done j hj)
  obtain ⟨f,hf,all⟩ := lift Finset.univ
  exact ⟨f,hf,fun i => all i (Finset.mem_univ i)⟩

end F25
