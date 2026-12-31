import Flow24Target
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

variable {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
local notation "V" => Fin k → ℝ

private def variation (d : Derivation ℚ ℝ ℝ) (G : (V) →ₗ[ℝ] (V) →ₗ[ℝ] ℝ) :
    (V) →ₗ[ℝ] (V) →ₗ[ℝ] ℝ :=
  let D := fun (v : V) i => d (v i)
  let f := fun (u v : V) => d (G u v) - G (D u) v - G u (D v)
  have da (x y : V) : D (x + y) = D x + D y := funext fun _ => map_add d _ _
  have ds (a : ℝ) (x : V) : D (a • x) = a • D x + d a • x := by
    funext j
    change d (a * x j) = a * d (x j) + d a * x j
    rw [d.leibniz, smul_eq_mul,smul_eq_mul,mul_comm (x j)]
  { toFun := fun u => {
      toFun := f u
      map_add' := by intro v w; simp only [f,da,map_add]; abel
      map_smul' := by
        intro a v
        simp only [f,ds,map_smul,map_add,d.leibniz,smul_eq_mul,RingHom.id_apply]
        ring }
    map_add' := by
      intro v w
      apply LinearMap.ext; intro u
      change f (v+w) u = f v u + f w u
      simp only [f,da,map_add,add_apply]; abel
    map_smul' := by
      intro a v
      apply LinearMap.ext; intro u
      change f (a • v) u = a * f v u
      simp only [f,ds,map_smul,map_add,add_apply,smul_apply,d.leibniz,smul_eq_mul]
      ring }

set_option maxHeartbeats 800000 in
theorem flowClaim : FlowClaim := by
  intro k X _ _ H hi P ps q sym diag F
  obtain ⟨d,dd⟩ := prescribeClaim (Function.uncurry H) (algebraic23 _ hi) (Function.uncurry F)
  let D := fun (v : Fin k → ℝ) i => d (v i)
  have hD (i) : D (H i) = F i := funext fun j => dd (i,j)
  obtain ⟨L,hL⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr ps)
  have pl (x : X) : P (L x) = x := DFunLike.congr_fun hL x
  let G := (q.toLinearMap.comp P).compl₂ P
  let T := variation d G
  have tv (v w) : T v w =
      d (q (P v) (P w)) - q (P (D v)) (P w) - q (P v) (P (D w)) := rfl
  have sy (v w) : T v w = T w v := by
    rw [tv,tv,sym (P v),sym (P (D v)),sym (P v) (P (D w))]
    abel
  have zero (v w) (hv : P v = 0) (hw : P w = 0) : T v w = 0 := by
    rw [tv,hv,hw]; simp
  let S := T.compl₂ L
  let Z := q.symm.toLinearMap.comp (S - (2:ℝ)⁻¹ • (S.comp (L.comp P)))
  have z (v w) : q (Z v) w = T v (L w) - (2:ℝ)⁻¹ * T (L (P v)) (L w) := by
    unfold Z
    rw [comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨Z,?_,?_⟩
  · intro i
    let v := H i
    have pz : P (v - L (P v)) = 0 := by rw [map_sub, pl, sub_self]
    have a := zero _ _ pz pz
    simp only [map_sub,sub_apply,sy (L (P v)) v] at a
    have a' := tv v v
    rw [show q (P v) (P v) = 0 from diag i,map_zero,show D v = F i from hD i,sym (P (F i))] at a'
    rw [map_add,sym _ (Z _),z]
    change T v (L (P v)) - (2:ℝ)⁻¹ * T (L (P v)) (L (P v)) + q (P v) (P (F i)) = 0
    linear_combination (a' - a) / 2
  · intro i j a ha
    refine ⟨d a,?_⟩
    let v := H i - a • H j
    have pv : P v = 0 := by simp [v,ha]
    have dv : D v = F i - (a • F j + d a • H j) := by
      funext t
      change d (H i t - a * H j t) = F i t - (a * F j t + d a * H j t)
      rw [map_sub,d.leibniz,smul_eq_mul,smul_eq_mul,← hD i,← hD j]
      simp only [D,mul_comm (H j t)]
    have zv : Z v = -P (D v) := by
      apply q.injective
      ext w
      rw [z,pv,map_zero,map_zero,zero_apply,mul_zero,sub_zero,tv,pv,pl]
      simp
    rw [dv, map_sub P, map_add P,map_smul P,map_smul P] at zv
    unfold v at zv
    rw [map_sub,map_smul,sub_eq_iff_eq_add] at zv
    rw [zv,smul_add]
    abel

theorem traceClaim : TraceClaim := by
  intro k X Y _ _ _ _ H J hi opp span P Q ps qs q sym diag M hm
  have aux (i) (v : Fin k → ℝ) : q (M (Q (J i))) (P v) = 0 := by
    let F : Arr23 k := Pi.single i v
    obtain ⟨Z,hz,_⟩ := flowClaim H hi P ps q sym diag F
    have zero (l) : q (M (Q (J l))) (Z (H l)) + q (M (Q (J l))) (P (F l)) = 0 := by
      obtain ⟨a,h⟩ := hm l
      rw [← map_add,h,map_smul,smul_apply,hz l,smul_zero]
    have eq : ∑ l, q (M (Q (J l))) (Z (H l)) = 0 :=
      opp (((q.toLinearMap.comp (M.comp Q)).compl₂ Z).flip)
    have e := Finset.sum_eq_zero (s := Finset.univ) (fun l _ => zero l)
    rw [Finset.sum_add_distrib,eq,zero_add,Finset.sum_eq_single i] at e
    · simpa [F] using e
    · intro j _ ne
      simp [F,ne]
    · simp
  have sub : Submodule.span ℝ (Set.range J) ≤ ker (M.comp Q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_ker.mpr
    apply q.injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := ps x
    exact aux i v
  rw [span] at sub
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := qs y
  exact mem_ker.mp (sub (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ _)))
end F24
