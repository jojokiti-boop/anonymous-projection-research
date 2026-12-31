import Track22Target
open Module LinearMap F19
noncomputable section
namespace F22
variable {K Z X W V E : Type} [Field K] [Infinite K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E]

omit [Infinite K] in
private theorem avoid22 (g h : X →ₗ[K] W) (inj : Function.Injective g) :
    ∃ s : Set K, s.Finite ∧ ∀ t ∉ s, Function.Injective (g + t • h) := by
  obtain ⟨l,hl⟩ := g.exists_leftInverse_of_injective (ker_eq_bot.mpr inj)
  let T : Module.End K X := -(l.comp h)
  refine ⟨_, (T.finite_hasEigenvalue.image (fun x => x⁻¹)).insert 0, ?_⟩
  intro t ht
  have nt : t ≠ 0 := fun eq => ht (Or.inl eq)
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x eq
  by_contra hx
  apply ht
  right
  refine ⟨t⁻¹,?_,inv_inv _⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
  have t1 := congrArg l eq
  have back : l (g x) = x := LinearMap.ext_iff.mp hl x
  rw [add_apply,smul_apply,map_add,map_smul,back,map_zero] at t1
  change -(l (h x)) = t⁻¹ • x
  conv_rhs => rw [eq_neg_of_add_eq_zero_left t1]
  rw [smul_neg,inv_smul_smul₀ nt]

/-- The enlarged pencil has finitely many exceptional scalars. -/
private theorem block22 (T : X →ₗ[K] X) (x : X)
    (f : X →ₗ[K] V →ₗ[K] E) (inj : Function.Injective (f x)) :
    ∃ t : K, t ≠ 0 ∧ Function.Injective ((LinearMap.id : X →ₗ[K] X) + t • T) ∧
      ∀ y : X, y + t • T y = x → Function.Injective (f y) := by
  let b := Module.finBasis K V
  let I := Fin (finrank K V)
  let ins (z : X) : V →ₗ[K] (I → X) :=
    LinearMap.pi (fun i => (b.coord i).smulRight z)
  let out : (I → X) →ₗ[K] E :=
    { toFun := fun p => ∑ i, f (p i) (b i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have ev (z : X) (v : V) : out (ins z v) = f z v := by
    change (∑ i, f ((b.repr v) i • z) (b i)) = _
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_apply]
  let g : ((I → X) × V) →ₗ[K] (I → X) × E :=
    { toFun := fun p => (p.1 - ins x p.2, out p.1)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_sub] }
  let h : ((I → X) × V) →ₗ[K] (I → X) × E :=
    { toFun := fun p => (fun i => T (p.1 i), 0)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl }
  have gi : Function.Injective g := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨p,v⟩ hp
    have a : p - ins x v = 0 := congrArg Prod.fst hp
    have c : out p = 0 := congrArg Prod.snd hp
    rw [sub_eq_zero.mp a,ev] at c
    have zv := inj (c.trans (map_zero _).symm)
    rw [sub_eq_zero.mp a,zv,map_zero]
    rfl
  obtain ⟨s,fs,hs⟩ := avoid22 g h gi
  obtain ⟨r,fr,hr⟩ := avoid22 LinearMap.id T Function.injective_id
  obtain ⟨t,ht⟩ := ((fs.union fr).insert 0).exists_notMem
  refine ⟨t,fun e => ht (Or.inl e),hr t (fun e => ht (Or.inr (Or.inr e))),?_⟩
  intro y hy
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro v hv
  have z : (g + t • h) (ins y v,v) = 0 := by
    apply Prod.ext
    · funext i
      change ((b.repr v) i • y - (b.repr v) i • x) + t • T ((b.repr v) i • y) = 0
      rw [← hy,smul_add,map_smul,smul_comm t ((b.repr v) i)]
      abel
    · change out (ins y v) + t • (0 : E) = 0
      rw [ev,hv,smul_zero,add_zero]
  have hi := hs t (fun e => ht (Or.inr (Or.inl e)))
  exact congrArg Prod.snd (hi (z.trans (map_zero _).symm))

omit [Infinite K] in
private theorem line22 (P : Z →ₗ[K] X →ₗ[K] W) (a u : Z) (R : W →ₗ[K] X)
    (data : kernelChart P a R) (x : X) (hx : P a x = 0) (t : K)
    (ti : Function.Injective ((LinearMap.id : X →ₗ[K] X) + t • R.comp (P u))) :
    ∃ y, y + t • R (P u y) = x ∧ P (a + t • u) y = 0 ∧
      ∀ c, finrank K (range (P c)) ≤ finrank K (range (P (a + t • u))) := by
  have chart : chartMap P a R (a + t • u) =
      (LinearMap.id : X →ₗ[K] X) + t • R.comp (P u) := by
    ext z
    simp [chartMap]
  have nd : LinearMap.det (chartMap P a R (a + t • u)) ≠ 0 := by
    rw [chart]
    exact (isUnit_det _ ((Module.End.isUnit_iff _).mpr ⟨ti,injective_iff_surjective.mp ti⟩)).ne_zero
  obtain ⟨mb,sol,_⟩ := data.2.2 _ nd
  obtain ⟨py,yy⟩ := sol x hx
  rw [chart] at yy py
  exact ⟨_,yy,py,mb⟩

set_option maxHeartbeats 600000 in
theorem trackClaim : TrackClaim := by
  intro K Z X W _ _ _ _ _ _ _ _ _ P a maxima x hx
  obtain ⟨R,hR⟩ := chartAtClaim P a maxima
  refine ⟨R,hR,?_⟩
  intro u
  let T := R.comp (P u)
  constructor
  · let J := (P a).comp T - P u
    by_contra bad
    have ne : J x ≠ 0 := sub_ne_zero.mpr bad
    let r : X →ₗ[K] K →ₗ[K] W :=
      { toFun := fun y => (LinearMap.id : K →ₗ[K] K).smulRight (J y)
        map_add' := by intros; ext; simp [smul_add]
        map_smul' := by intros; ext; simp [smul_comm] }
    have inj : Function.Injective (r x) := by
      apply ker_eq_bot.mp
      apply ker_eq_bot'.mpr
      intro c e
      change c • J x = 0 at e
      exact (smul_eq_zero.mp e).resolve_right ne
    obtain ⟨t,tn,ti,good⟩ := block22 T x r inj
    obtain ⟨y,rel,py,_⟩ := line22 P a u R hR x hx t ti
    have e := congrArg (P a) rel
    rw [map_add,map_smul,hx] at e
    rw [map_add,map_smul,add_apply,smul_apply] at py
    have jy : J y = 0 := sub_eq_zero.mpr
      ((smul_right_inj tn).mp (add_left_cancel (e.trans py.symm)))
    apply one_ne_zero (α := K)
    apply good y rel
    change (1 : K) • J y = (0 : K) • J y
    rw [jy,smul_zero,smul_zero]
  intro V E _ _ _ _ _ f mf v hv
  let U := range (f x)
  obtain ⟨s,hs⟩ := (f x).rangeRestrict.exists_rightInverse_of_surjective (f x).range_rangeRestrict
  have sec (q : U) : f x (s q) = q.val := congrArg Subtype.val (LinearMap.ext_iff.mp hs q)
  let L : X →ₗ[K] (U × K) →ₗ[K] E :=
    { toFun := fun y => ((f y).comp s).coprod ((LinearMap.id : K →ₗ[K] K).smulRight (f (T y) v))
      map_add' := by intros; apply LinearMap.ext; rintro ⟨p,c⟩; simp [smul_add]; abel
      map_smul' := by
        intro a y
        apply LinearMap.ext
        rintro ⟨p,c⟩
        change f (a • y) (s p) + c • f (T (a • y)) v = a • (f y (s p) + c • f (T y) v)
        rw [map_smul,map_smul,map_smul,smul_apply,smul_apply,smul_add,smul_comm c a] }
  by_contra failed
  have inj : Function.Injective (L x) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨q,c⟩ e
    change f x (s q) + c • f (T x) v = 0 at e
    rw [sec] at e
    have cz : c = 0 := by
      by_contra nz
      apply failed
      apply (U.smul_mem_iff nz).mp
      change c • f (T x) v ∈ U
      rw [eq_neg_of_add_eq_zero_right e]
      exact U.neg_mem q.property
    subst c
    rw [zero_smul,add_zero] at e
    exact Prod.ext (Subtype.ext e) rfl
  obtain ⟨t,tn,ti,good⟩ := block22 T x L inj
  obtain ⟨y,rel,py,mb⟩ := line22 P a u R hR x hx t ti
  change y + t • T y = x at rel
  have ev := congrArg (fun z => f z v) rel
  change f (y + t • T y) v = f x v at ev
  rw [map_add,map_smul,add_apply,smul_apply,hv] at ev
  have inside : f (T y) v ∈ range (f y) := by
    apply ((range (f y)).smul_mem_iff tn).mp
    rw [eq_neg_of_add_eq_zero_right ev]
    exact Submodule.neg_mem _ ⟨v,rfl⟩
  let L' : (U × K) →ₗ[K] range (f y) :=
    (L y).codRestrict _ (fun z => Submodule.add_mem _ ⟨s z.1,rfl⟩
      (Submodule.smul_mem _ z.2 inside))
  have more := (LinearMap.finrank_le_finrank_of_injective
     (f := L') (fun p q e => good y rel (congrArg Subtype.val e))).trans (mf _ mb y py)
  rw [finrank_prod,finrank_self] at more
  exact Nat.not_succ_le_self _ more
end F22
