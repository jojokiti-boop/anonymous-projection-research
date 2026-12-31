import GaleTarget
open LinearMap Module
namespace F18

theorem pencilClaim : PencilClaim := by
  classical
  intro K X W _ _ _ _ _ _ _ P Q hm x hx
  by_contra hz
  let U := range P
  let addDir : U × K →ₗ[K] W :=
    U.subtype.coprod ((LinearMap.id : K →ₗ[K] K).smulRight (Q x))
  have inj : ker addDir = ⊥ := by
    apply ker_eq_bot'.mpr
    rintro ⟨y,c⟩ h
    change (y : W) + c • Q x = 0 at h
    have cz : c = 0 := by
      by_contra hc
      apply hz
      apply (U.smul_mem_iff hc).mp
      rw [eq_neg_of_add_eq_zero_right h]
      exact U.neg_mem y.property
    subst c
    rw [zero_smul, add_zero] at h
    have yz : y = 0 := Subtype.ext h
    rw [yz]
    rfl
  obtain ⟨G,hG⟩ := addDir.exists_leftInverse_of_injective inj
  let R := (LinearMap.fst K U K).comp G
  have proj (y : U) (c : K) : R (y.val + c • Q x) = y := by
    change (G (addDir (y,c))).1 = y
    exact congrArg Prod.fst (LinearMap.ext_iff.mp hG (y,c))
  have ident (y : U) : R y.val = y := by simpa using proj y 0
  have rz : R (Q x) = 0 := by simpa using proj 0 1
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have sec (y : U) : P (S y) = y.val := by
    exact congrArg Subtype.val (LinearMap.ext_iff.mp hS y)
  let T : Module.End K U := R.comp (Q.comp S)
  obtain ⟨t,ht⟩ := T.finite_hasEigenvalue.exists_notMem
  let L := t • P - Q
  let F : U × K →ₗ[K] range L :=
    L.rangeRestrict.comp (S.coprod ((LinearMap.id : K →ₗ[K] K).smulRight x))
  have fi : ker F = ⊥ := by
    apply ker_eq_bot'.mpr
    rintro ⟨y,c⟩ h
    have e : t • P (S y + c • x) - Q (S y + c • x) = 0 :=
      congrArg Subtype.val h
    rw [map_add, map_smul, hx, smul_zero, add_zero, sec, map_add, map_smul,
      sub_eq_zero] at e
    have yr : t • y = T y := by
      have a := congrArg R e
      rw [map_smul, ident, map_add, map_smul, rz, smul_zero, add_zero] at a
      exact a
    have yz : y = 0 := by
      by_contra hy
      apply ht
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (x := y) ⟨Module.End.mem_eigenspace_iff.mpr yr.symm,hy⟩
    subst y
    simp only [Submodule.coe_zero, smul_zero, map_zero, zero_add] at e
    have cz : c = 0 := by
      by_contra hc
      apply hz
      apply (U.smul_mem_iff hc).mp
      rw [← e]
      exact U.zero_mem
    subst c
    rfl
  have more := (LinearMap.finrank_le_finrank_of_injective
    (LinearMap.ker_eq_bot.mp fi)).trans (hm t)
  rw [finrank_prod, finrank_self] at more
  exact Nat.not_succ_le_self _ more

theorem liftClaim : LiftClaim := by
  intro K V E W I _ _ _ _ _ _ _ _ _ _ C H hm A ha L
  have vary (t : K) : t • incidence C H - incidence C L = incidence C (t • H - L) := by
    ext F i
    simp [incidence]
  have hx : incidence C H A = 0 := funext ha
  obtain ⟨B,hB⟩ := pencilClaim (incidence C H) (incidence C L)
    (by intro t; rw [vary]; exact hm _) A hx
  refine ⟨B,fun i => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact congrFun hB i

theorem cokernelClaim : CokernelClaim := by
  classical
  intro K V E W I _ _ _ _ _ _ _ _ _ _ C H hm A w ha hw hsum i v
  let L : I → V := fun j => if j = i then v else 0
  obtain ⟨B,hB⟩ := liftClaim C H hm A ha L
  have aux (j : I) : w j (B (H j)) = w j (A (L j)) := by
    have a := hw j _ (hB j)
    rwa [map_sub, sub_eq_zero] at a
  have s := hsum B
  simp_rw [aux] at s
  simpa [L, apply_ite] using s

theorem galeClaim : GaleClaim := by
  classical
  intro K V U E W I _ _ _ _ _ _ _ _ _ _ _ _ _ C H J hm orth span b A D ha hd v u
  let w : I → E →ₗ[K] K := fun i => b.flip (D (J i))
  have hs (B : V →ₗ[K] E) : ∑ i, w i (B (H i)) = 0 := by
    let e := Module.finBasis K V
    calc
      _ = ∑ i, ∑ j, b (B (e j)) (D ((e.coord j (H i)) • J i)) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [← e.sum_repr (H i)]
        simp only [map_sum, map_smul, Basis.coord_apply, w, flip_apply]
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        rw [← map_sum, ← map_sum, orth, map_zero, map_zero]
  have ann : Submodule.span K (Set.range J) ≤ ker ((b (A v)).comp D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact cokernelClaim C H hm A w ha hd hs i v
  rw [span] at ann
  exact ann (Submodule.mem_top : u ∈ (⊤ : Submodule K U))

end F18
