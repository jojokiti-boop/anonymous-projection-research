import PairPlane25Target
open Module LinearMap F24
noncomputable section
namespace F25

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Tangents vanishing on a prescribed first subspace. -/
private def killPlane25 (D : Submodule ℝ (X →ₗ[ℝ] Y)) (U : Submodule ℝ X) :
    Submodule ℝ (X →ₗ[ℝ] Y) where
  carrier := {f | f ∈ D ∧ U ≤ ker f}
  zero_mem' := ⟨D.zero_mem, by simp⟩
  add_mem' := by
    intro f g h j
    refine ⟨D.add_mem h.1 j.1, ?_⟩
    intro x hx
    apply mem_ker.mpr
    rw [LinearMap.add_apply, mem_ker.mp (h.2 hx), mem_ker.mp (j.2 hx), zero_add]
  smul_mem' := by
    intro r f h
    refine ⟨D.smul_mem r h.1, ?_⟩
    intro x hx
    apply mem_ker.mpr
    rw [LinearMap.smul_apply, mem_ker.mp (h.2 hx), smul_zero]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem killBottom25 (D : Submodule ℝ (X →ₗ[ℝ] Y)) :
    killPlane25 D ⊥ = D := by
  exact le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,bot_le⟩)

private theorem lineDim25 {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (m : V →ₗ[ℝ] (X →ₗ[ℝ] Y)) (n : ℕ) (ub : finrank ℝ (ker m) ≤ n) :
    finrank ℝ V ≤ finrank ℝ X * finrank ℝ Y + n := by
  have prev := (range m).finrank_le
  rw [finrank_linearMap] at prev
  exact m.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add prev ub)

set_option maxHeartbeats 350000 in
/-- A restriction to W costs at most dim(W) times the dimension
of the target subspace. U records earlier restrictions in the flag. -/
private theorem dropRange25 (D : Submodule ℝ (X →ₗ[ℝ] Y))
    (U W : Submodule ℝ X) (N : Submodule ℝ Y)
    (van : ∀ f ∈ D, ∀ x ∈ W, f x ∈ N) :
    finrank ℝ (killPlane25 D U) ≤
    finrank ℝ W * finrank ℝ N + finrank ℝ (killPlane25 D (U ⊔ W)) := by
  let B := killPlane25 D U
  let res : B →ₗ[ℝ] (W →ₗ[ℝ] N) :=
    { toFun f := (f.val.comp W.subtype).codRestrict N
        (fun x => van f.val f.property.1 x.val x.property)
      map_add' := by intros; apply LinearMap.ext; intro x; apply Subtype.ext; simp
      map_smul' := by intros; apply LinearMap.ext; intro x; apply Subtype.ext; simp }
  have sub : (ker res).map B.subtype ≤ killPlane25 D (U ⊔ W) := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨f.property.1, sup_le f.property.2 ?_⟩
    intro w hw
    apply mem_ker.mpr
    exact congrArg Subtype.val (LinearMap.ext_iff.mp (mem_ker.mp hf) ⟨w,hw⟩)
  have ub := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at ub
  exact lineDim25 res _ ub

private theorem dropCost25 (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ))
    (U W : Submodule ℝ X) (N : Submodule ℝ Y)
    (van : ∀ f ∈ D, ∀ x ∈ W, ∀ y ∈ N, f x y = 0) :
    finrank ℝ (killPlane25 D U) ≤
    finrank ℝ W * finrank ℝ N.dualAnnihilator + finrank ℝ (killPlane25 D (U ⊔ W)) :=
  dropRange25 D U W N.dualAnnihilator (fun f hf x hx =>
    (Submodule.mem_dualAnnihilator _).mpr (van f hf x hx))

/-- After killing U, evaluation descends to (X/U) × Y. -/
private theorem afterDrop25 {I : Type} [Fintype I] (x : I → X) (y : I → Y)
    (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)) (U : Submodule ℝ X)
    (van : ∀ f ∈ D, ∀ i, f (x i) (y i) = 0) :
    finrank ℝ (killPlane25 D U) + finrank ℝ (range (pairedEval24 (U.mkQ ∘ x) y)) ≤
      finrank ℝ (X ⧸ U) * finrank ℝ Y := by
  let B := killPlane25 D U
  let E := pairedEval24 (U.mkQ ∘ x) y
  let a : B →ₗ[ℝ] ((X ⧸ U) →ₗ[ℝ] Dual ℝ Y) :=
    { toFun f := U.liftQ f.val f.property.2
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro z
        obtain ⟨w,rfl⟩ := U.mkQ_surjective z
        rfl
      map_smul' := by
        intro r g
        apply LinearMap.ext
        intro z
        obtain ⟨w,rfl⟩ := U.mkQ_surjective z
        rfl }
  have inj : Function.Injective a := by
    intro f g eq
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact LinearMap.ext_iff.mp eq (U.mkQ z)
  have sub : range a ≤ ker E := by
    rintro _ ⟨f,rfl⟩
    exact mem_ker.mpr (funext (van f.val f.property.1))
  have ub := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at ub
  have eq := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := (X ⧸ U) →ₗ[ℝ] Dual ℝ Y) (V₂ := I → ℝ) E
  rw [finrank_linearMap,Subspace.dual_finrank_eq] at eq
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left ub _).trans eq.le

private theorem growLine25 (K U : Submodule ℝ X) (le : K ≤ U)
    (dk : finrank ℝ K = 1) (du : finrank ℝ U = 2) :
    ∃ W : Submodule ℝ X, W ≤ U ∧ finrank ℝ W = 1 ∧ K ⊔ W = U := by
  obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp (show ¬ U ≤ K from by
    intro sub
    have := Submodule.finrank_mono sub
    omega)
  let W := Submodule.span ℝ ({x} : Set X)
  have sub : W ≤ U := (Submodule.span_singleton_le_iff_mem x U).mpr hx
  have dw : finrank ℝ W = 1 := finrank_span_singleton (show x ≠ 0 from
    fun e => hx' (e.symm ▸ K.zero_mem))
  refine ⟨W,sub,dw,Submodule.eq_of_le_of_finrank_le (sup_le le sub) ?_⟩
  by_contra! h
  have eq : K = K ⊔ W := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have mem : x ∈ K ⊔ W := (le_sup_right : W ≤ K ⊔ W) (Submodule.subset_span rfl)
  exact hx' (eq.symm ▸ mem)

variable {k : ℕ} {x : Fin (2*k) → X} {y : Fin (2*k) → Y}
  {L : Fin (2*k) → Submodule ℝ X} {M : Fin (2*k) → Submodule ℝ Y}
  {q : X ≃ₗ[ℝ] Dual ℝ X} {t : Y ≃ₗ[ℝ] Dual ℝ Y}
  {D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)}

theorem costOne25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (link : Link25 k x y L M D) (u : Fin (2*k)) (du : finrank ℝ (L u) = 2) :
    finrank ℝ D + finrank ℝ (range (pairedEval24 ((L u).mkQ ∘ x) y)) ≤ 12 := by
  have first := dropCost25 D ⊥ (L u) (M u) (fun f hf => link.van f hf u)
  rw [killBottom25, sup_of_le_right bot_le, du] at first
  have m := Subspace.finrank_add_finrank_dualAnnihilator_eq (M u)
  rw [← link.same, du, sy.dim] at m
  have last := afterDrop25 x y D (L u) (fun f hf i =>
    link.van f hf i _ (sx.mem i) _ (sy.mem i))
  rw [sy.dim] at last
  have qd := (L u).finrank_quotient_add_finrank
  rw [du, sx.dim] at qd
  omega

set_option maxHeartbeats 800000 in
/-- With two meeting planes the three successive costs are 1, 2, 2.
The common line can pair only through the annihilator of both partners. -/
theorem costMeet25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (link : Link25 k x y L M D) (u v : Fin (2*k))
    (du : finrank ℝ (L u) = 2) (dv : finrank ℝ (L v) = 2)
    (dk : finrank ℝ (L u ⊓ L v : Submodule ℝ X) = 1) :
    finrank ℝ D + finrank ℝ (range (pairedEval24
      ((L u ⊔ L v : Submodule ℝ X).mkQ ∘ x) y)) ≤ 9 := by
  let K : Submodule ℝ X := L u ⊓ L v
  let H : Submodule ℝ X := L u ⊔ L v
  let N : Submodule ℝ Y := M u ⊔ M v
  obtain ⟨U,ui,dU,ug⟩ := growLine25 K (L u) inf_le_left dk du
  obtain ⟨V,vi,dV,vg⟩ := growLine25 K (L v) inf_le_right dk dv
  have first := dropCost25 D ⊥ K N (by
    intro f hf x hx y hy
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, link.van f hf u x hx.1 z hz, link.van f hf v x hx.2 w hw, zero_add])
  have second := dropCost25 D K U (M u) (fun f hf a ha => link.van f hf u a (ui ha))
  have third := dropCost25 D (L u) V (M v) (fun f hf a ha => link.van f hf v a (vi ha))
  have eq : L u ⊔ V = H := by
    change L u ⊔ V = L u ⊔ L v
    rw [← vg, ← sup_assoc, sup_eq_left.mpr (show K ≤ L u from inf_le_left)]
  rw [killBottom25, sup_of_le_right bot_le, show finrank ℝ K = 1 from dk, one_mul] at first
  rw [ug, dU, one_mul] at second
  rw [eq, dV, one_mul] at third
  have mh := Submodule.finrank_sup_add_finrank_inf_eq (L u) (L v)
  rw [du, dv, dk] at mh
  have mn := Submodule.finrank_sup_add_finrank_inf_eq (M u) (M v)
  rw [← link.meet, ← link.same, ← link.same v, du, dv, dk] at mn
  have mu := Subspace.finrank_add_finrank_dualAnnihilator_eq (M u)
  have mv := Subspace.finrank_add_finrank_dualAnnihilator_eq (M v)
  have mm := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  rw [← link.same, du, sy.dim] at mu
  rw [← link.same, dv, sy.dim] at mv
  rw [sy.dim] at mm
  have last := afterDrop25 x y D H (fun f hf i =>
    link.van f hf i _ (sx.mem i) _ (sy.mem i))
  rw [sy.dim] at last
  have qd := H.finrank_quotient_add_finrank
  rw [sx.dim] at qd
  change finrank ℝ N + 1 = 2 + 2 at mn
  change finrank ℝ H + 1 = 2 + 2 at mh
  change finrank ℝ D + finrank ℝ (range (pairedEval24 (H.mkQ ∘ x) y)) ≤ 9
  omega

end F25
