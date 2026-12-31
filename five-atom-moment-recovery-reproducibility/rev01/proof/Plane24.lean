import Plane24Target

open Module LinearMap F18 F19 F21 F23
noncomputable section
namespace F24

theorem planeStrictClaim : PlaneStrictClaim := by
  intro k H C A rank sol p
  dsimp only
  rintro ⟨w,ne,all⟩
  have nw : w.val ≠ 0 := fun h => ne (Subtype.ext h)
  let V := Fin k → ℝ
  let f : Dual ℝ V →ₗ[ℝ] (↥(pᶜ : Finset (Fin (2*k))) → ℝ) :=
    LinearMap.pi fun i => Dual.eval ℝ V (H i.val)
  let g : ker f →ₗ[ℝ] RMap (Fin k) Slots23 :=
    (LinearMap.smulRightₗ.flip w.val).comp (ker f).subtype
  have gv (u : ker f) (v : V) : g u v = u.val v • w.val := rfl
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have z : u.val v • w.val = 0 := DFunLike.congr_fun hu v
    exact (smul_eq_zero.mp z).resolve_right nw
  have sub : range g ≤ ker (incidence C H) := by
    rintro _ ⟨u,rfl⟩
    apply mem_ker.mpr
    funext i
    change C i (g u (H i)) = 0
    rw [gv,map_smul]
    by_cases hi : i ∈ p
    · rw [show C i w.val = 0 from mem_ker.mp (all i hi),smul_zero]
    · have z : u.val (H i) = 0 :=
        congrFun (mem_ker.mp u.property) ⟨i,Finset.mem_compl.mpr hi⟩
      rw [z,zero_smul]
  have strict : range g < ker (incidence C H) := by
    apply lt_of_le_of_ne sub
    intro equal
    have mem : A ∈ range g := by rw [equal]; exact mem_ker.mpr (funext sol)
    obtain ⟨u,hu⟩ := mem
    have line : range A ≤ Submodule.span ℝ {w.val} := by
      rintro _ ⟨v,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨u.val v,DFunLike.congr_fun hu v⟩
    have bound := Submodule.finrank_mono line
    rw [rank,finrank_span_singleton nw] at bound
    omega
  have a := Submodule.finrank_lt_finrank_of_lt strict
  rw [LinearMap.finrank_range_of_inj inj] at a
  have b := (range f).finrank_le
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at b
  have c := f.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq, show finrank ℝ V = k by rw [finrank_pi,Fintype.card_fin]] at c
  have bound := Finset.card_le_univ p
  rw [Fintype.card_fin] at bound
  exact (show p.card + 1 ≤ k + (finrank ℝ (ker f) + 1) by omega).trans
    (Nat.add_le_add_left a k)

theorem planeClaim : PlaneClaim := by
  intro k hk H fs C A rank sol p
  let L := fun i => (ker (C i)).comap (range A).subtype
  let U := ⨆ i : p, L i.val
  obtain ⟨s,sub,cs⟩ := Finset.exists_subset_card_eq (min_le_right k p.card)
  let P := Submodule.span ℝ (Set.range (fun i : s => H i.val))
  have large : min k p.card ≤ finrank ℝ P := by
    have h := linearIndependent_iff_card_le_finrank_span.mp
      (fs s (cs.le.trans (min_le_left _ _)))
    rw [Fintype.card_coe,cs] at h
    exact h
  let B := A.rangeRestrict.comp P.subtype
  have ub : range B ≤ U := by
    have le : P ≤ U.comap A.rangeRestrict := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      apply (le_iSup (fun j : p => L j.val) ⟨i.val,sub i.property⟩)
      exact mem_ker.mpr (sol i.val)
    rintro _ ⟨v,rfl⟩
    exact le v.property
  have kb : (ker B).map P.subtype ≤ ker A := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hv))
  have dk := Submodule.finrank_mono kb
  rw [Submodule.finrank_map_subtype_eq] at dk
  have dr := Submodule.finrank_mono ub
  have rk := A.finrank_range_add_finrank_ker
  rw [rank,finrank_pi,Fintype.card_fin] at rk
  have balance := B.finrank_range_add_finrank_ker
  have max := U.finrank_le.trans rank.le
  change (_ → _) ∧ (k ≤ p.card → finrank ℝ U = 4) ∧ (p.card = k-1 → 3 ≤ finrank ℝ U)
  refine ⟨fun w => ?_,fun _ => ?_,fun _ => ?_⟩
  · exact le_trans (Nat.le_succ _) (planeStrictClaim H C A rank sol p w)
  · omega
  · omega

end F24
