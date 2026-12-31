import Param24Target
import Mathlib.Tactic.Ring

open Module LinearMap Submodule
noncomputable section
namespace F24

variable {X I : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

theorem nullPairClaim : NullPairClaim := by
  intro X _ _ _ dim q sym x y nx xx yy
  constructor
  · intro xy
    let S := span ℝ ({x,y} : Set X)
    have ann : S.map q.toLinearMap ≤ S.dualAnnihilator := by
      unfold S
      rw [Submodule.map_span]
      apply span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      have sub : S ≤ ker (q u) := by
        apply span_le.mpr
        intro v hv
        apply mem_ker.mpr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
        · exact xx
        · exact xy
        · exact (sym _ _).trans xy
        · exact yy
      exact (mem_dualAnnihilator _).mpr fun _ hv => mem_ker.mp (sub hv)
    have b := Submodule.finrank_mono ann
    rw [LinearEquiv.finrank_map_eq] at b
    have a := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    have sub : span ℝ {x} ≤ S := span_mono (by simp)
    have eq := eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton nx]; omega)
    have mem : y ∈ span ℝ {x} := eq.symm ▸ (show y ∈ S from subset_span (by simp))
    obtain ⟨a,ha⟩ := mem_span_singleton.mp mem
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,rfl⟩
    rw [map_smul,xx,smul_zero]

omit [FiniteDimensional ℝ X] in
private theorem nullBase24 (dim : finrank ℝ X = 3)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (x : I → X) (sp : span ℝ (Set.range x) = ⊤) :
    ∃ i j, q (x i) (x j) ≠ 0 := by
  have active : ∃ i, x i ≠ 0 := by
    by_contra! h
    have sub : span ℝ (Set.range x) ≤ ⊥ := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (mem_bot ℝ).mpr (h i)
    rw [sp] at sub
    have b := Submodule.finrank_mono sub
    rw [finrank_top, finrank_bot, dim] at b
    omega
  obtain ⟨i,hi⟩ := active
  refine ⟨i,?_⟩
  by_contra! h
  have h0 : q (x i) = 0 := by
    apply LinearMap.ext_on sp
    rintro _ ⟨j,rfl⟩
    exact h j
  exact hi (q.injective (h0.trans (map_zero q).symm))

private theorem nullPerp24 (dim : finrank ℝ X = 3)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (sym : ∀ u v, q u v = q v u)
    (x y : X) (xx : q x x = 0) (xy : q x y ≠ 0) :
    ∃ z : X, q x z = 0 ∧ q y z = 0 ∧ q z z ≠ 0 := by
  let P := (q x).prod (q y)
  have nz : ker P ≠ ⊥ := by
    intro bad
    have a := P.finrank_range_add_finrank_ker
    have b := (range P).finrank_le
    rw [bad,finrank_bot,dim] at a
    rw [finrank_prod,finrank_self] at b
    omega
  obtain ⟨z,hz,ne⟩ := (Submodule.ne_bot_iff _).mp nz
  have xz : q x z = 0 := congrArg Prod.fst (mem_ker.mp hz)
  have yz : q y z = 0 := congrArg Prod.snd (mem_ker.mp hz)
  refine ⟨z,xz,yz,?_⟩
  intro zz
  have nx : x ≠ 0 := fun e => xy (by rw [e,map_zero,LinearMap.zero_apply])
  obtain ⟨a,rfl⟩ := (nullPairClaim dim q sym x z nx xx zz).mp xz
  rw [map_smul,smul_eq_mul,sym y x] at yz
  exact ne (by rw [(mul_eq_zero.mp yz).resolve_right xy,zero_smul])

private abbrev Vec24 := Fin 3 → ℝ

private theorem vecEq24 {v w : Vec24}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  funext i
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨h0,h1,h2,fun j => Fin.elim0 j⟩

/-- A hyperbolic pair scaled against its orthogonal line gives homogeneous
conic coordinates. No square root or signature choice is required. -/
private theorem chart24 (dim : finrank ℝ X = 3)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (sym : ∀ u v, q u v = q v u)
    (x y z : X) (xx : q x x = 0) (yy : q y y = 0) (xy : q x y = -(q z z / 2))
    (xz : q x z = 0) (yz : q y z = 0) (zz : q z z ≠ 0) :
    ∃ e : X ≃ₗ[ℝ] Vec24, ∀ w, q w w = 0 → e w 0 * e w 2 = (e w 1)^2 := by
  let p (i : Fin 3) : Vec24 →ₗ[ℝ] ℝ := LinearMap.proj i
  let L := (p 0).smulRight x + (p 1).smulRight z + (p 2).smulRight y
  have ev (v : Vec24) : L v = v 0 • x + v 1 • z + v 2 • y := rfl
  have Ly (v : Vec24) : q y (L v) = v 0 * q x y := by
    rw [ev, map_add, map_add, map_smul, map_smul, map_smul, yz, yy, sym y x,
      smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul]
  have Lz (v : Vec24) : q z (L v) = v 1 * q z z := by
    rw [ev, map_add, map_add, map_smul, map_smul, map_smul, sym z x, sym z y, xz, yz,
      smul_zero, smul_zero, add_zero, zero_add, smul_eq_mul]
  have Lx (v : Vec24) : q x (L v) = v 2 * q x y := by
    rw [ev, map_add, map_add, map_smul, map_smul, map_smul, xz, xx, smul_zero, smul_zero, zero_add,
      zero_add, smul_eq_mul]
  have nxy : q x y ≠ 0 := by rw [xy]; exact neg_ne_zero.mpr (div_ne_zero zz two_ne_zero)
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have a := (Ly v).symm
    have b := (Lz v).symm
    have c := (Lx v).symm
    rw [hv,map_zero] at a b c
    exact vecEq24 ((mul_eq_zero.mp a).resolve_right nxy)
      ((mul_eq_zero.mp b).resolve_right zz) ((mul_eq_zero.mp c).resolve_right nxy)
  have card : finrank ℝ Vec24 = finrank ℝ X := by rw [finrank_pi, Fintype.card_fin, dim]
  let B := LinearEquiv.ofBijective L
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank card).mp inj⟩
  refine ⟨B.symm,?_⟩
  intro w hw
  let v := B.symm w
  have h : L v = w := B.apply_symm_apply w
  have formula : q (L v) (L v) = q z z * ((v 1)^2 - v 0 * v 2) := by
    conv_lhs => arg 1; rw [ev]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Lx, Ly, Lz, xy, smul_eq_mul]
    ring
  rw [h, hw] at formula
  exact (sub_eq_zero.mp ((mul_eq_zero.mp formula.symm).resolve_left zz)).symm

private theorem homogeneous24 (dim : finrank ℝ X = 3)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (sym : ∀ u v, q u v = q v u)
    (x : I → X) (sp : span ℝ (Set.range x) = ⊤) (null : ∀ i, q (x i) (x i) = 0) :
    ∃ e : X ≃ₗ[ℝ] Vec24, ∀ w, q w w = 0 → e w 0 * e w 2 = (e w 1)^2 := by
  obtain ⟨i,j,ij⟩ := nullBase24 dim q x sp
  obtain ⟨z,iz,jz,zz⟩ := nullPerp24 dim q sym _ _ (null i) ij
  let a := -(q z z / 2) / q (x i) (x j)
  refine chart24 dim q sym (a • x i) (x j) z ?_ (null j) ?_ ?_ jz zz
  · simp only [map_smul, LinearMap.smul_apply, null, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ ij
  · rw [map_smul, LinearMap.smul_apply, iz, smul_zero]


/-- The simultaneous change of affine chart induced by the shear of the
binary coordinates [u:v] ↦ [u+s v:v]. -/
private def shear24 (s : ℝ) : Vec24 ≃ₗ[ℝ] Vec24 := by
  let p (i : Fin 3) : Vec24 →ₗ[ℝ] ℝ := LinearMap.proj i
  let L : Vec24 →ₗ[ℝ] Vec24 :=
    LinearMap.pi ![p 0 + (2*s) • p 1 + s^2 • p 2, p 1 + s • p 2, p 2]
  refine LinearEquiv.ofInjectiveEndo L ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  have a : v 0 + (2*s)*v 1 + s^2*v 2 = 0 := congrFun hv 0
  have b : v 1 + s*v 2 = 0 := congrFun hv 1
  have c : v 2 = 0 := congrFun hv 2
  rw [c,mul_zero,add_zero] at b
  rw [b,c,mul_zero,mul_zero,add_zero,add_zero] at a
  exact vecEq24 a b c

private theorem shearEquation24 (v : Vec24) (eq : v 0 * v 2 = (v 1)^2) (s : ℝ) :
    shear24 s v 0 * shear24 s v 2 = (shear24 s v 1)^2 := by
  change (v 0 + (2*s)*v 1 + s^2*v 2)*v 2 = (v 1 + s*v 2)^2
  rw [add_mul, add_mul, eq]
  ring

private theorem shearSafe24 (v : Vec24) (eq : v 0 * v 2 = (v 1)^2)
    (s : ℝ) (hs : s ≠ -(v 1) / v 2) :
    shear24 s v 0 = 0 → shear24 s v = 0 := by
  intro bad
  have a := shearEquation24 v eq s
  rw [bad,zero_mul,sq] at a
  have b : shear24 s v 1 = 0 := or_self_iff.mp (mul_eq_zero.mp a.symm)
  refine vecEq24 bad b ?_
  change v 2 = 0
  by_contra h
  change v 1 + s*v 2 = 0 at b
  exact hs ((eq_div_iff h).mpr (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact b)))

private theorem scaled24 (w : Vec24) (eq : w 0 * w 2 = (w 1)^2) (safe : w 0 = 0 → w = 0) :
    w = w 0 • ![1, w 1 / w 0, (w 1 / w 0)^2] := by
  by_cases z : w 0 = 0
  · rw [z,zero_smul]
    exact safe z
  have h : w 0 * (w 1 / w 0) = w 1 := mul_div_cancel₀ _ z
  refine vecEq24 ?_ h.symm ?_
  · exact (mul_one _).symm
  · change w 2 = w 0 * (w 1 / w 0)^2
    apply mul_left_cancel₀ z
    rw [eq, ← mul_assoc, ← sq, ← mul_pow, h]

theorem paramClaim : ParamClaim := by
  intro X I _ _ _ _ dim q sym x sp null
  obtain ⟨e,he⟩ := homogeneous24 dim q sym x sp null
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨s,hs⟩ := (Set.finite_range (fun i => -(e (x i) 1) / e (x i) 2)).exists_notMem
  let f := e.trans (shear24 s)
  refine ⟨f, fun i => f (x i) 1 / f (x i) 0, fun i => f (x i) 0, fun i => ?_⟩
  exact scaled24 (f (x i)) (shearEquation24 _ (he _ (null i)) s)
    (shearSafe24 _ (he _ (null i)) s (fun h => hs ⟨i,h.symm⟩))

end F24
