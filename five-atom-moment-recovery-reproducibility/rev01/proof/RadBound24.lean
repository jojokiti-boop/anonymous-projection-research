import RadBound24Target
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

section Pairing
variable {I W : Type} [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 1000000 in
/-- A complement only in the orthogonal sense is sufficient. The two
subspaces may intersect, and either restricted form may be singular. -/
theorem tangentPair24 (C : I → Space23 →ₗ[ℝ] W) (S T : Submodule ℝ Space23)
    (b : Pair23) (ds : finrank ℝ S = 4) (dt : finrank ℝ T = 4)
    (ortho : ∀ x ∈ S, ∀ y ∈ T, b x y = 0)
    (null : ∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) :
    ∃ f : tangent22 C S →ₗ[ℝ] (S →ₗ[ℝ] T →ₗ[ℝ] ℝ),
      Function.Injective f ∧
      ∀ u i (x : S) (y : T), C i x.val = 0 → C i y.val = 0 → f u x y = 0 := by
  let q : Space23 →ₗ[ℝ] Module.Dual ℝ T := b.toLinearMap.compl₂ T.subtype
  have eq : ker q = S := by
    have sub : S ≤ ker q := by
      intro x hx
      apply mem_ker.mpr
      apply LinearMap.ext
      intro y
      exact ortho x hx y.val y.property
    have inj : Function.Injective (b.toLinearMap.comp (ker q).subtype) :=
      b.injective.comp (ker q).subtype_injective
    have le : range (b.toLinearMap.comp (ker q).subtype) ≤ T.dualAnnihilator := by
      rintro _ ⟨x,rfl⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro y hy
      exact LinearMap.ext_iff.mp (mem_ker.mp x.property) ⟨y,hy⟩
    have dim := Submodule.finrank_mono le
    rw [finrank_range_of_inj inj] at dim
    have size := Subspace.finrank_add_finrank_dualAnnihilator_eq T
    rw [dt, show finrank ℝ Space23 = 8 from by simp [Space23,Slots23]] at size
    have small (i j k : ℕ) (h : i ≤ j) (g : 4+j = 8) (l : k=4) : i ≤ k := by omega
    exact (Submodule.eq_of_le_of_finrank_le sub (small _ _ _ dim size ds)).symm
  let l := S.liftQ q eq.ge
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    change q z = 0 at hx
    apply (quotientZero23 S z).mpr
    rw [← eq]
    exact mem_ker.mpr hx
  let f : tangent22 C S →ₗ[ℝ] (S →ₗ[ℝ] Module.Dual ℝ T) :=
    { toFun u := l.comp u.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine ⟨f, ?_, ?_⟩
  · intro u v e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact inj (LinearMap.ext_iff.mp e x)
  · intro u i x y hx hy
    obtain ⟨z,hz,h⟩ := u.property i x hx
    change l (u.val x) y = 0
    rw [← h]
    exact null i z y.val (mem_ker.mp hz) hy

end Pairing

section Count
variable {I S T U X Y : Type}
  [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem bound16 (f : U →ₗ[ℝ] (S →ₗ[ℝ] T →ₗ[ℝ] ℝ))
    (inj : Function.Injective f) (x : I → S) (y : I → T)
    (hz : ∀ u i, f u (x i) (y i) = 0) (P : S →ₗ[ℝ] X) (Q : T →ₗ[ℝ] Y)
    (ds : finrank ℝ S = 4) (dt : finrank ℝ T = 4) :
    finrank ℝ U + finrank ℝ (range (pairedEval24 (P ∘ x) (Q ∘ y))) ≤ 16 := by
  have incl : range f ≤ ker (pairedEval24 x y) := by
    rintro _ ⟨u,rfl⟩
    exact mem_ker.mpr (funext (hz u))
  have le := Submodule.finrank_mono incl
  rw [finrank_range_of_inj inj] at le
  have sub : range (pairedEval24 (P ∘ x) (Q ∘ y)) ≤ range (pairedEval24 x y) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.compl₁₂ P Q,rfl⟩
  have bound := Submodule.finrank_mono sub
  have count := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := S →ₗ[ℝ] Module.Dual ℝ T) (V₂ := I → ℝ) (pairedEval24 x y)
  rw [finrank_linearMap,Subspace.dual_finrank_eq,ds,dt] at count
  rw [Nat.add_comm]
  exact (Nat.add_le_add bound le).trans count.le


omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] [FiniteDimensional ℝ U] in
/-- Killing both quotient kernels makes the bilinear form descend.
A section provides a linear realization and is eliminated on inputs. -/
private theorem quotientCount24
    (f : U →ₗ[ℝ] (S →ₗ[ℝ] T →ₗ[ℝ] ℝ)) (inj : Function.Injective f)
    (x : I → S) (y : I → T) (hz : ∀ u i, f u (x i) (y i) = 0)
    (P : S →ₗ[ℝ] X) (Q : T →ₗ[ℝ] Y)
    (hp : Function.Surjective P) (hq : Function.Surjective Q)
    (dx : finrank ℝ X = 3) (dy : finrank ℝ Y = 3)
    (left : ∀ u s, P s = 0 → ∀ t, f u s t = 0)
    (right : ∀ u t, Q t = 0 → ∀ s, f u s t = 0) :
    finrank ℝ U + finrank ℝ (range (pairedEval24 (P ∘ x) (Q ∘ y))) ≤ 9 := by
  obtain ⟨l,hl⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  obtain ⟨r,hr⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr hq)
  let g : U →ₗ[ℝ] (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) :=
    { toFun u := (f u).compl₁₂ l r
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have ev (u s t) : g u (P s) (Q t) = f u s t := by
    have a := left u (l (P s) - s)
      (by rw [map_sub, show P (l (P s)) = P s from LinearMap.ext_iff.mp hl _, sub_self]) (r (Q t))
    have b := right u (r (Q t) - t)
      (by rw [map_sub, show Q (r (Q t)) = Q t from LinearMap.ext_iff.mp hr _, sub_self]) s
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at a
    rw [map_sub, sub_eq_zero] at b
    exact a.trans b
  have ig : Function.Injective g := by
    intro u v e
    apply inj
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro t
    rw [← ev,← ev,e]
  have incl : range g ≤ ker (pairedEval24 (P ∘ x) (Q ∘ y)) := by
    rintro _ ⟨u,rfl⟩
    exact mem_ker.mpr (funext fun i => (ev u (x i) (y i)).trans (hz u i))
  have bound := Submodule.finrank_mono incl
  rw [finrank_range_of_inj ig] at bound
  have count := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := X →ₗ[ℝ] Module.Dual ℝ Y) (V₂ := I → ℝ) (pairedEval24 (P ∘ x) (Q ∘ y))
  rw [finrank_linearMap,Subspace.dual_finrank_eq,dx,dy] at count
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left bound _).trans count.le


private theorem prodBound24 {V L M N Z : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (l : V →ₗ[ℝ] (L →ₗ[ℝ] M)) (r : V →ₗ[ℝ] (N →ₗ[ℝ] Z)) :
    finrank ℝ V ≤ finrank ℝ L * finrank ℝ M + finrank ℝ N * finrank ℝ Z +
      finrank ℝ (ker (l.prod r)) := by
  have count := (l.prod r).finrank_range_add_finrank_ker
  have bound := (range (l.prod r)).finrank_le
  rw [finrank_prod,finrank_linearMap,finrank_linearMap] at bound
  exact count.ge.trans (Nat.add_le_add_right bound _)

set_option maxHeartbeats 1600000 in
private theorem restrictionCount24
    (f : U →ₗ[ℝ] (S →ₗ[ℝ] T →ₗ[ℝ] ℝ)) (inj : Function.Injective f)
    (x : I → S) (y : I → T) (hz : ∀ u i, f u (x i) (y i) = 0)
    (P : S →ₗ[ℝ] X) (Q : T →ₗ[ℝ] Y)
    (hp : Function.Surjective P) (hq : Function.Surjective Q)
    (dx : finrank ℝ X = 3) (dy : finrank ℝ Y = 3)
    (ds : finrank ℝ S = 4) (dt : finrank ℝ T = 4)
    (A : Submodule ℝ S) (B : Submodule ℝ T)
    (left : ∀ u (s : ker P) t, t ∈ B → f u s.val t = 0)
    (right : ∀ u (t : ker Q) s, s ∈ A → f u s t.val = 0) :
    finrank ℝ U + finrank ℝ (range (pairedEval24 (P ∘ x) (Q ∘ y))) +
    finrank ℝ A + finrank ℝ B ≤ 17 := by
  let l : U →ₗ[ℝ] (ker P →ₗ[ℝ] B.dualAnnihilator) :=
    { toFun u := ((f u).comp (ker P).subtype).codRestrict B.dualAnnihilator
        (fun s => (Submodule.mem_dualAnnihilator _).mpr (left u s))
      map_add' := by intros; apply LinearMap.ext; intro s; apply Subtype.ext; simp
      map_smul' := by intros; apply LinearMap.ext; intro s; apply Subtype.ext; simp }
  let r : U →ₗ[ℝ] (ker Q →ₗ[ℝ] A.dualAnnihilator) :=
    { toFun u := ((f u).flip.comp (ker Q).subtype).codRestrict A.dualAnnihilator
        (fun t => (Submodule.mem_dualAnnihilator _).mpr (right u t))
      map_add' := by intros; apply LinearMap.ext; intro t; apply Subtype.ext; ext; simp
      map_smul' := by intros; apply LinearMap.ext; intro t; apply Subtype.ext; ext; simp }
  let g := l.prod r
  have center : finrank ℝ (ker g) +
      finrank ℝ (range (pairedEval24 (P ∘ x) (Q ∘ y))) ≤ 9 := by
    refine quotientCount24 (f.comp (ker g).subtype)
      (inj.comp (ker g).subtype_injective) x y (fun u => hz u.val) P Q hp hq dx dy ?_ ?_
    · intro u s hs t
      have z : l u.val = 0 := congrArg Prod.fst (mem_ker.mp u.property)
      have e := LinearMap.ext_iff.mp z ⟨s,hs⟩
      exact LinearMap.ext_iff.mp (congrArg Subtype.val e) t
    · intro u t ht s
      have z : r u.val = 0 := congrArg Prod.snd (mem_ker.mp u.property)
      have e := LinearMap.ext_iff.mp z ⟨t,ht⟩
      exact LinearMap.ext_iff.mp (congrArg Subtype.val e) s
  have p1 : finrank ℝ (ker P) = 1 := by
    have he := P.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hp,finrank_top,dx,ds] at he
    omega
  have q1 : finrank ℝ (ker Q) = 1 := by
    have he := Q.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hq,finrank_top,dy,dt] at he
    omega
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  rw [ds] at a
  rw [dt] at b
  have bound := prodBound24 (V := U)
    (L := ker P) (M := B.dualAnnihilator) (N := ker Q) (Z := A.dualAnnihilator) l r
  rw [p1,q1,one_mul,one_mul] at bound
  have arith (a b a' b' g0 m n : ℕ)
      (h1 : a + a' = 4) (h2 : b + b' = 4) (h3 : m ≤ b' + a' + g0)
      (h5 : g0 + n ≤ 9) : m + n + a + b ≤ 17 := by omega
  exact arith _ _ _ _ _ _ _ a b bound center

end Count

set_option maxHeartbeats 1000000 in
theorem radBoundClaim : RadBoundClaim := by
  intro I W X Y _ _ _ _ _ _ _ _ C S T b ds dt ortho null P Q hp hq dx dy x y hx hy L M D R
  obtain ⟨f,inj,hf⟩ := tangentPair24 C S T b ds dt ortho null
  have hz (u i) := hf u i (x i) (y i) (hx i) (hy i)
  refine ⟨bound16 f inj x y hz P Q ds dt, ?_⟩
  intro p hl hm
  refine restrictionCount24 f inj x y hz P Q hp hq dx dy ds dt _ _ ?_ ?_
  · intro u s t ht
    have sub : (⨆ i ∈ p, M i : Submodule ℝ T) ≤ ker (f u s.val) := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro v hv
      exact hf u i _ _ (hl i hi s.property) hv
    exact sub ht
  · intro u t s hs
    have sub : (⨆ i ∈ p, L i : Submodule ℝ S) ≤ ker ((f u).flip t.val) := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro v hv
      exact hf u i _ _ hv (hm i hi t.property)
    exact sub hs

end F24
