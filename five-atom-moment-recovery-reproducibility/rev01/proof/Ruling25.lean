import Ruling25Target
open Module LinearMap
open scoped Classical
noncomputable section
namespace F25

section Binary
variable {W : Type} [AddCommGroup W] [Module ℝ W]

private theorem skew25 (b : W →ₗ[ℝ] Dual ℝ W) (alt : ∀ w, b w w = 0) (x y : W) :
    b y x = -b x y := by
  have h := alt (x+y)
  rw [map_add b, LinearMap.add_apply, map_add, map_add, alt, alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

private theorem blade25 (e : Basis (Fin 2) ℝ W)
    (b : W →ₗ[ℝ] Dual ℝ W) (alt : ∀ w, b w w = 0) (h : b (e 0) (e 1) = 0) :
    ∀ x y, b x y = 0 := by
  have zero : b = 0 := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    fin_cases i <;> fin_cases j
    · exact alt _
    · exact h
    · exact (skew25 b alt _ _).trans ((congrArg Neg.neg h).trans neg_zero)
    · exact alt _
  intro x y
  rw [zero, LinearMap.zero_apply, LinearMap.zero_apply]

private theorem binaryRad25 (e : Basis (Fin 2) ℝ W)
    (b : W →ₗ[ℝ] Dual ℝ W) (alt : ∀ w, b w w = 0)
    (x : W) (nx : x ≠ 0) (rad : ∀ y, b x y = 0) :
    ∀ u v, b u v = 0 := by
  apply blade25 e b alt
  by_contra ne
  have ne' : b (e 1) (e 0) ≠ 0 := by rw [skew25 b alt]; exact neg_ne_zero.mpr ne
  have eq := e.sum_repr x
  rw [Fin.sum_univ_two] at eq
  have hz (i : Fin 2) := rad (e i)
  rw [← eq, map_add, map_smul, map_smul] at hz
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at hz
  have z := hz 0
  have t := hz 1
  rw [alt, smul_zero, zero_add] at z
  rw [alt, smul_zero, add_zero] at t
  apply nx
  rw [← eq, (smul_eq_zero.mp z).resolve_right ne', (smul_eq_zero.mp t).resolve_right ne,
    zero_smul, zero_smul, zero_add]

private def tr25 (e : Basis (Fin 2) ℝ W) : (W →ₗ[ℝ] W) →ₗ[ℝ] ℝ where
  toFun F := e.coord 0 (F (e 0)) + e.coord 1 (F (e 1))
  map_add' := by intro F G; simp; ring
  map_smul' := by intro r F; simp [mul_add]

-- The trace-zero operators preserve every alternating form on a
-- binary space infinitesimally, without specifying a generator.
private theorem binaryTrace25 (e : Basis (Fin 2) ℝ W)
    (b : W →ₗ[ℝ] Dual ℝ W) (alt : ∀ w, b w w = 0)
    (F : W →ₗ[ℝ] W) (hf : tr25 e F = 0) :
    ∀ x y, b (F x) y - b (F y) x = 0 := by
  let B := b.comp F - (b.comp F).flip
  have h (x y) : B x y = b (F x) y - b (F y) x := rfl
  suffices he : B (e 0) (e 1) = 0 from
    blade25 e B (fun x => by rw [h,sub_self]) he
  change e.repr (F (e 0)) 0 + e.repr (F (e 1)) 1 = 0 at hf
  rw [h, ← e.sum_repr (F (e 0)), ← e.sum_repr (F (e 1)), Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    alt, mul_zero, zero_add, add_zero, skew25 b alt (e 0) (e 1), smul_eq_mul]
  rw [mul_neg, sub_neg_eq_add, ← add_mul,hf,zero_mul]

end Binary

section Geometry
variable {X : Type} [AddCommGroup X] [Module ℝ X] {U V : Submodule ℝ X}
  {q : X ≃ₗ[ℝ] Dual ℝ X}

private theorem maximal25 [FiniteDimensional ℝ X] (dim : finrank ℝ X = 4)
    (q : X ≃ₗ[ℝ] Dual ℝ X) (W : Submodule ℝ X) (dw : finrank ℝ W = 2)
    (nul : ∀ a ∈ W, ∀ b ∈ W, q a b = 0) :
    ∀ z, (∀ y ∈ W, q z y = 0) → z ∈ W := by
  let f := q.toLinearMap.comp W.subtype
  have inj : Function.Injective f := q.injective.comp W.subtype_injective
  have incl : range f ≤ W.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (nul x x.property)
  have eq : range f = W.dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_le incl ?_
    rw [finrank_range_of_inj inj]
    have sz := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  intro z hz
  have mem : q z ∈ range f := by rw [eq]; exact (Submodule.mem_dualAnnihilator _).mpr hz
  obtain ⟨x,hx⟩ := mem
  exact (show (x : X) = z from q.injective hx) ▸ x.property

-- If u+v is null in U+V, the two summands are orthogonal.
private theorem component25 (sym : ∀ x y, q x y = q y x)
    (cp : IsCompl U V)
    (nu : ∀ x ∈ U, ∀ y ∈ U, q x y = 0)
    (nv : ∀ x ∈ V, ∀ y ∈ V, q x y = 0)
    (x : X) (hx : q x x = 0) : q (Submodule.IsCompl.projection cp x) x = 0 := by
  have a := Submodule.IsCompl.projection_apply_mem cp x
  have b := Submodule.IsCompl.projection_apply_mem cp.symm x
  let u := Submodule.IsCompl.projection cp x
  let v := Submodule.IsCompl.projection cp.symm x
  have e : u+v = x := Submodule.IsCompl.projection_add_projection_eq_self cp x
  have h : q (u+v) (u+v) = 0 := by rw [e,hx]
  rw [map_add q, LinearMap.add_apply, map_add, map_add, nu _ a _ a, nv _ b _ b,
    zero_add, add_zero, sym v u] at h
  change q u x = 0
  exact (congrArg (q u) e.symm).trans (by rw [map_add,nu _ a _ a,zero_add,add_self_eq_zero.mp h])

open Submodule
variable {W : Submodule ℝ X}

-- The alternating form (a,b) ↦ q(π a,b) on W vanishes whenever
-- W meets U or V nontrivially. Here π projects onto U along V.
private theorem mixed25 [FiniteDimensional ℝ X] (sym : ∀ x y, q x y = q y x)
    (cp : IsCompl U V)
    (nu : ∀ x ∈ U, ∀ y ∈ U, q x y = 0)
    (nv : ∀ x ∈ V, ∀ y ∈ V, q x y = 0)
    (dw : finrank ℝ W = 2) (nw : ∀ x ∈ W, ∀ y ∈ W, q x y = 0)
    (mix : ¬ (Disjoint W U ∧ Disjoint W V)) :
    ∀ a ∈ W, ∀ b ∈ W, q (Submodule.IsCompl.projection cp a) b = 0 := by
  let p := Submodule.IsCompl.projection cp
  let b := (q.toLinearMap.comp (p.comp W.subtype)).compl₂ W.subtype
  let e := Module.finBasisOfFinrankEq ℝ W dw
  have alt (x : W) : b x x = 0 :=
    component25 sym cp nu nv _ (nw _ x.property _ x.property)
  have rad : ∃ x : W, x ≠ 0 ∧ ∀ y, b x y = 0 := by
    rw [Submodule.disjoint_def,Submodule.disjoint_def] at mix
    by_cases h : ∀ x ∈ W, x ∈ U → x = 0
    · have bad : ¬ (∀ x ∈ W, x ∈ V → x = 0) := fun a => mix ⟨h,a⟩
      push_neg at bad
      obtain ⟨x,hx,hv,nx⟩ := bad
      refine ⟨⟨x,hx⟩,fun eq => nx (congrArg Subtype.val eq),?_⟩
      intro y
      change q (Submodule.IsCompl.projection cp x) y.val = 0
      rw [(Submodule.IsCompl.projection_apply_eq_zero_iff cp).mpr hv,
        map_zero,LinearMap.zero_apply]
    · push_neg at h
      obtain ⟨x,hx,hu,nx⟩ := h
      refine ⟨⟨x,hx⟩,fun eq => nx (congrArg Subtype.val eq),?_⟩
      intro y
      change q (Submodule.IsCompl.projection cp (⟨x,hu⟩ : U)) y.val = 0
      rw [Submodule.IsCompl.projection_apply_left cp]
      exact nw _ hx _ y.property
  obtain ⟨x,nx,hx⟩ := rad
  intro a ha d hd
  exact binaryRad25 e b alt x nx hx ⟨a,ha⟩ ⟨d,hd⟩

private theorem classify25 [FiniteDimensional ℝ X] (dim : finrank ℝ X = 4)
    (sym : ∀ x y, q x y = q y x) (cp : IsCompl U V)
    (du : finrank ℝ U = 2) (dv : finrank ℝ V = 2)
    (nu : ∀ x ∈ U, ∀ y ∈ U, q x y = 0)
    (nv : ∀ x ∈ V, ∀ y ∈ V, q x y = 0)
    (dw : finrank ℝ W = 2) (nw : ∀ x ∈ W, ∀ y ∈ W, q x y = 0)
    (mix : ¬ (Disjoint W U ∧ Disjoint W V)) (eu : W ≠ U) (ev : W ≠ V) :
    finrank ℝ (W ⊓ U : Submodule ℝ X) = 1 ∧
    finrank ℝ (W ⊓ V : Submodule ℝ X) = 1 := by
  let A := W ⊓ U
  let B := W ⊓ V
  have split : A ⊔ B = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    intro x hx
    let a := Submodule.IsCompl.projection cp x
    let b := Submodule.IsCompl.projection cp.symm x
    have eq : a+b=x := Submodule.IsCompl.projection_add_projection_eq_self cp x
    have hw : a ∈ W := maximal25 dim q W dw nw a (mixed25 sym cp nu nv dw nw mix x hx)
    have hv : b ∈ W := by
      have e : a+b ∈ W := eq.symm ▸ hx
      exact (W.add_mem_iff_right hw).mp e
    exact Submodule.mem_sup.mpr ⟨a,⟨hw,Submodule.IsCompl.projection_apply_mem cp x⟩,
      b,⟨hv,Submodule.IsCompl.projection_apply_mem cp.symm x⟩,eq⟩
  have dis : Disjoint A B := cp.disjoint.mono inf_le_right inf_le_right
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [split,dis.eq_bot,finrank_bot,dw] at eq
  have small (P : Submodule ℝ X) (dp : finrank ℝ P = 2) (ep : W ≠ P) :
      finrank ℝ (W ⊓ P : Submodule ℝ X) < 2 := by
    rw [← dw]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    exact ep (Submodule.eq_of_le_of_finrank_le (inf_eq_left.mp h) (by rw [dp,dw]))
  have ha : finrank ℝ A < 2 := small U du eu
  have hb : finrank ℝ B < 2 := small V dv ev
  change finrank ℝ A = 1 ∧ finrank ℝ B = 1
  omega

-- Every plane transverse to V transports the same trace condition
-- to U. We need neither its graph slope nor a chosen alternating form.
private theorem transverse25 [FiniteDimensional ℝ X] (sym : ∀ x y, q x y = q y x)
    (cp : IsCompl U V) (nu : ∀ x ∈ U, ∀ y ∈ U, q x y = 0)
    (nv : ∀ x ∈ V, ∀ y ∈ V, q x y = 0)
    (du : finrank ℝ U = 2) (dw : finrank ℝ W = 2)
    (nw : ∀ x ∈ W, ∀ y ∈ W, q x y = 0)
    (dis : Disjoint W V) (e : Basis (Fin 2) ℝ U) (F : U →ₗ[ℝ] U) (hf : tr25 e F = 0) :
    let p := U.linearProjOfIsCompl V cp
    ∀ x ∈ W, ∀ y ∈ W, q (F (p x)).val y - q (F (p y)).val x = 0 := by
  intro p
  let l := p.comp W.subtype
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro x h
    exact Subtype.ext ((Submodule.disjoint_def.mp dis) x x.property
      ((Submodule.linearProjOfIsCompl_apply_eq_zero_iff cp).mp h))
  have onto : Function.Surjective l :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dw.trans du.symm)).mp inj
  let E := LinearEquiv.ofBijective l ⟨inj,onto⟩
  let j := W.subtype.comp E.symm.toLinearMap
  let b := (q.toLinearMap.comp U.subtype).compl₂ j
  have ret (x : U) : p (j x) = x := E.apply_symm_apply _
  have alt (x : U) : b x x = 0 := by
    have a : j x ∈ W := (E.symm x).property
    have h : q (p (j x)).val (j x) = 0 := component25 sym cp nu nv _ (nw _ a _ a)
    rw [ret] at h
    exact h
  intro x hx y hy
  have eq := binaryTrace25 e b alt F hf (p x) (p y)
  change q (F (p x)).val (j (p y)) - q (F (p y)).val (j (p x)) = 0 at eq
  have back (u : X) (hu : u ∈ W) : j (p u) = u :=
    congrArg Subtype.val (E.symm_apply_apply ⟨u,hu⟩)
  rwa [back _ hx,back _ hy] at eq

private def crossForm25 (q : X ≃ₗ[ℝ] Dual ℝ X) (p : X →ₗ[ℝ] U) :
    (U →ₗ[ℝ] U) →ₗ[ℝ] (X →ₗ[ℝ] Dual ℝ X) where
  toFun F :=
    let b := q.toLinearMap.comp (U.subtype.comp (F.comp p))
    b - b.flip
  map_add' := by
    intro F G
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change q (F (p a) + G (p a) : U) b - q (F (p b) + G (p b) : U) a =
      (q (F (p a) : U) b - q (F (p b) : U) a) + (q (G (p a) : U) b - q (G (p b) : U) a)
    rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add,
      LinearMap.add_apply,LinearMap.add_apply]
    abel
  map_smul' := by
    intro c F
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change q (c • F (p a) : U) b - q (c • F (p b) : U) a =
      c • (q (F (p a) : U) b - q (F (p b) : U) a)
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul,
      map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_sub]

private theorem form25 (q : X ≃ₗ[ℝ] Dual ℝ X) (p : X →ₗ[ℝ] U)
    (F : U →ₗ[ℝ] U) (x y : X) :
    crossForm25 q p F x y = q (F (p x)).val y - q (F (p y)).val x := rfl

-- Add an unrestricted scalar to the infinitesimal isometry corresponding
-- to crossForm25. Duality with q turns the form into an endomorphism.
private def action25 (q : X ≃ₗ[ℝ] Dual ℝ X) (p : X →ₗ[ℝ] U)
    (M : Submodule ℝ (U →ₗ[ℝ] U)) : (↥M × ℝ) →ₗ[ℝ] (X →ₗ[ℝ] X) where
  toFun z := q.symm.toLinearMap.comp (crossForm25 q p z.1.val + z.2 • q.toLinearMap)
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, add_smul, comp_add]
    abel
  map_smul' := by
    intro c a
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,
      RingHom.id_apply,smul_eq_mul,mul_smul,← smul_add,comp_smul]

private theorem actionEval25 (q : X ≃ₗ[ℝ] Dual ℝ X) (p : X →ₗ[ℝ] U)
    (M : Submodule ℝ (U →ₗ[ℝ] U)) (z : ↥M × ℝ) (x y : X) :
    q (action25 q p M z x) y = crossForm25 q p z.1.val x y + z.2 * q x y := by
  change q (q.symm _) y = _
  rw [q.apply_symm_apply]
  rfl

private theorem actionInj25 (sym : ∀ x y, q x y = q y x)
    (cp : IsCompl U V) (e : Basis (Fin 2) ℝ U)
    (nu : ∀ x ∈ U, ∀ y ∈ U, q x y = 0)
    (M : Submodule ℝ (U →ₗ[ℝ] U)) :
    Function.Injective (action25 q (U.linearProjOfIsCompl V cp) M) := by
  let p := U.linearProjOfIsCompl V cp
  rw [injective_iff_map_eq_zero]
  intro z hz
  have eq (x y : X) := actionEval25 q p M z x y
  change action25 q p M z = 0 at hz
  simp only [hz,LinearMap.zero_apply,map_zero,form25] at eq
  have scalar : z.2 = 0 := by
    by_contra ne
    have zero (x y : X) : q x y = 0 := by
      have h := congrArg₂ (· + ·) (eq x y) (eq y x)
      simp only [sym y x,zero_add] at h
      have hh : z.2 * q x y + z.2 * q x y = 0 := by rw [h]; ring
      exact (mul_eq_zero.mp (add_self_eq_zero.mp hh)).resolve_left ne
    have ez : q (e 0).val = 0 := LinearMap.ext (zero _)
    exact e.ne_zero 0 (Subtype.ext (q.injective (ez.trans (map_zero _).symm)))
  refine Prod.ext ?_ scalar
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  change (z.1.val u).val = 0
  apply q.injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ U ⊔ V by rw [cp.sup_eq_top]; exact Submodule.mem_top)
  have h := eq u.val b
  rw [show p u.val = u from Submodule.linearProjOfIsCompl_apply_left cp u,
    show p b = 0 from (Submodule.linearProjOfIsCompl_apply_eq_zero_iff cp).mpr hb,
    map_zero,Submodule.coe_zero,map_zero,LinearMap.zero_apply,sub_zero,scalar,
    zero_mul,add_zero] at h
  change q (z.1.val u).val (a+b) = 0
  rw [map_add,nu _ (z.1.val u).property _ ha,zero_add,h]

end Geometry

private theorem costs25 {D I : Type} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] [Fintype I] {r : ℕ}
    (C : D →ₗ[ℝ] I → ℝ) (E : D →ₗ[ℝ] Fin r → ℝ)
    (dim : finrank ℝ D = 4) (z : D) (nz : z ≠ 0) (cx : C z = 0) :
    4 ≤ finrank ℝ (ker C ⊓ ker E : Submodule ℝ D) + min 3 (Fintype.card I) + r := by
  have pos : 0 < finrank ℝ (ker C) := finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨z,mem_ker.mpr cx,nz⟩))
  have c := (range C).finrank_le
  have e := (range E).finrank_le
  rw [finrank_pi] at c
  rw [finrank_pi,Fintype.card_fin] at e
  have s := C.finrank_range_add_finrank_ker
  have t := E.finrank_range_add_finrank_ker
  have j := Submodule.finrank_sup_add_finrank_inf_eq (ker C) (ker E)
  have h := (ker C ⊔ ker E : Submodule ℝ D).finrank_le
  omega

set_option maxHeartbeats 1800000 in
theorem rulingClaim : RulingClaim := by
  intro k X _ _ _ x L q side u v du dv dis
  let U := L u
  let V := L v
  have cp : IsCompl U V := (Submodule.isCompl_iff_disjoint _ _
    (by rw [side.dim]; change 4 ≤ finrank ℝ (L u) + finrank ℝ (L v); rw [du,dv])).mpr dis
  let p := U.linearProjOfIsCompl V cp
  let e := Module.finBasisOfFinrankEq ℝ U du
  let s := (Finset.univ.filter (cross25 L u v)).image L
  have labels (W : ↥s) : ∃ i, cross25 L u v i ∧ L i = W.val := by
    obtain ⟨i,h,he⟩ := Finset.mem_image.mp W.property
    exact ⟨i,(Finset.mem_filter.mp h).2,he⟩
  have two (W : ↥s) : finrank ℝ W.val = 2 := by
    obtain ⟨i,h,he⟩ := labels W
    rw [← he]
    exact h.1
  let b (W : ↥s) := Module.finBasisOfFinrankEq ℝ W.val (two W)
  let C : (U →ₗ[ℝ] U) →ₗ[ℝ] (↥s → ℝ) := {
    toFun F W := crossForm25 q p F (b W 0).val (b W 1).val
    map_add' := by intro F G; funext W; rw [map_add]; rfl
    map_smul' := by intro c F; funext W; rw [map_smul]; rfl }
  let E : (U →ₗ[ℝ] U) →ₗ[ℝ] (Fin (eps25 L u v) → ℝ) := {
    toFun F _ := tr25 e F
    map_add' := by intro F G; funext j; exact map_add _ _ _
    map_smul' := by intro c F; funext j; exact map_smul _ _ _ }
  let M := (ker C ⊓ ker E : Submodule ℝ (U →ₗ[ℝ] U))
  have scalar : C LinearMap.id = 0 := by
    funext W
    obtain ⟨i,hi,eq⟩ := labels W
    have mix : ¬ (Disjoint (L i) U ∧ Disjoint (L i) V) := by
      intro h
      have meet := hi.2.1
      rw [h.1.eq_bot,finrank_bot] at meet
      contradiction
    have h := mixed25 side.sym cp (side.nul u) (side.nul v) hi.1 (side.nul i) mix
    have both (j : Fin 2) : (b W j).val ∈ L i := by rw [eq]; exact (b W j).property
    change q (Submodule.IsCompl.projection cp (b W 0).val) (b W 1).val -
      q (Submodule.IsCompl.projection cp (b W 1).val) (b W 0).val = 0
    rw [h _ (both 0) _ (both 1), h _ (both 1) _ (both 0),sub_zero]
  have dim : finrank ℝ (U →ₗ[ℝ] U) = 4 := by
    rw [finrank_linearMap]; change finrank ℝ (L u) * finrank ℝ (L u) = 4; rw [du]
  have nz : (LinearMap.id : U →ₗ[ℝ] U) ≠ 0 :=
    fun h => e.ne_zero 0 (LinearMap.congr_fun h (e 0))
  have cost := costs25 C E dim LinearMap.id nz scalar
  rw [Fintype.card_coe] at cost
  change 4 ≤ finrank ℝ M + q25 L u v + eps25 L u v at cost
  have vanish (F : M) (i) (di : finrank ℝ (L i) = 2) :
      ∀ a ∈ L i, ∀ d ∈ L i, crossForm25 q p F.val a d = 0 := by
    by_cases third : Disjoint (L i) U ∧ Disjoint (L i) V
    · have yes : eps25 L u v = 1 := if_pos ⟨i,di,third⟩
      have trace : tr25 e F.val = 0 :=
        congrFun (mem_ker.mp F.property.2) ⟨0,by rw [yes]; decide⟩
      exact transverse25 side.sym cp (side.nul u) (side.nul v) du di (side.nul i)
        third.2 e F.val trace
    by_cases eu : L i = U
    · rw [eu]
      intro a ha d hd
      rw [form25,side.nul u _ (F.val (p a)).property _ hd,
        side.nul u _ (F.val (p d)).property _ ha,sub_zero]
    by_cases ev : L i = V
    · rw [ev]
      intro a ha d hd
      have zero (z) (hz : z ∈ V) : p z = 0 :=
        (Submodule.linearProjOfIsCompl_apply_eq_zero_iff cp).mpr hz
      rw [form25,zero a ha,zero d hd,map_zero,Submodule.coe_zero,map_zero,
        LinearMap.zero_apply,LinearMap.zero_apply,sub_zero]
    have cr : cross25 L u v i := ⟨di,classify25 side.dim side.sym cp du dv
      (side.nul u) (side.nul v) di (side.nul i) third eu ev⟩
    let W : ↥s := ⟨L i,Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cr⟩,rfl⟩⟩
    let B := ((crossForm25 q p F.val).comp W.val.subtype).compl₂ W.val.subtype
    have alt (a : W.val) : B a a = 0 := sub_self _
    have c0 : B (b W 0) (b W 1) = 0 := congrFun (mem_ker.mp F.property.1) W
    intro a ha d hd
    exact blade25 (b W) B alt c0 ⟨a,ha⟩ ⟨d,hd⟩
  refine ⟨range (action25 q p M),?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩ a ha
    rw [actionEval25,form25,sub_self,ha,mul_zero,add_zero]
  · rintro _ ⟨z,rfl⟩ i di a ha
    apply maximal25 side.dim q (L i) di (side.nul i)
    intro d hd
    rw [actionEval25,vanish _ _ di _ ha _ hd,side.nul _ _ ha _ hd,mul_zero,add_zero]
  · have inj : Function.Injective (action25 q p M) :=
      actionInj25 side.sym cp e (side.nul u) M
    letI : Module.Free ℝ ↥M := Module.Free.of_divisionRing ℝ ↥M
    rw [finrank_range_of_inj inj,finrank_prod,finrank_self]
    omega

end F25
