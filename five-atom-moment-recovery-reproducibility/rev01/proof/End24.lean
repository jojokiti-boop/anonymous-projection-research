import End24Target
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

/- The next three arguments adapt One22. The index set is arbitrary and
a zero slice need not have a small target. Only a large space of maps
together with absence of zero slices will force all targets equal. -/

def oneMaps24 {K X E I : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup E] [Module K E]
    (L : I → Submodule K X) (P : I → Submodule K E) :
    Submodule K (X →ₗ[K] E) where
  carrier := {f | ∀ i x, x ∈ L i → f x ∈ P i}
  zero_mem' := by intro i x _; exact (P i).zero_mem
  add_mem' := by intro f g h k i x hx; exact (P i).add_mem (h i x hx) (k i x hx)
  smul_mem' := by intro c f h i x hx; exact (P i).smul_mem c (h i x hx)


section Frame
variable {K X E I : Type} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

set_option maxHeartbeats 1000000 in
private theorem frame24 (L : I → Submodule K X) (P : I → Submodule K E)
    (hi : ∀ i, L i ≠ ⊥ → finrank K (P i) ≤ 4)
    (frame : ∃ e : Basis (Fin 3) K X, (∀ j, ∃ i, e j ∈ L i) ∧
      ∃ i, ∃ x ∈ L i, ∀ j, e.coord j x ≠ 0) :
    finrank K (oneMaps24 L P) ≤ 12 ∧
    ((∀ i, L i ≠ ⊥) → 12 ≤ finrank K (oneMaps24 L P) →
      ∃ D : Submodule K E, finrank K D = 4 ∧ ∀ i, P i = D) := by
  classical
  obtain ⟨e,h,δ,w,hw,dense⟩ := frame
  choose t ht using h
  let U := oneMaps24 L P
  let g : U →ₗ[K] (∀ j, P (t j)) :=
    { toFun f j := ⟨f.val (e j), f.property (t j) _ (ht j)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective g := by
    intro f f' eq
    apply Subtype.ext
    apply e.ext
    intro j
    exact congrArg Subtype.val (congrFun eq j)
  have size : finrank K U ≤ ∑ j, finrank K (P (t j)) := by
    have h' := (range g).finrank_le
    rw [finrank_range_of_inj inj,finrank_pi_fintype] at h'
    exact h'

  have sizeAll : finrank K U ≤ 12 := by
    have hu (j) : L (t j) ≠ ⊥ := by
      intro hz
      exact e.ne_zero j (show e j ∈ (⊥ : Submodule K X) from hz ▸ ht j)
    refine size.trans ?_
    have hle : ∑ j, finrank K (P (t j)) ≤ ∑ _ : Fin 3, (4 : ℕ) :=
      Finset.sum_le_sum fun j _ => hi _ (hu j)
    simpa using hle
  refine ⟨sizeAll, ?_⟩
  intro nz lo
  have hi' (i) := hi i (nz i)
  have all (j) : finrank K (P (t j)) = 4 := by
    refine le_antisymm (hi' _) ?_
    by_contra lt
    have c : ∑ j, finrank K (P (t j)) < ∑ _ : Fin 3, (4 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hi' _)
        ⟨j,Finset.mem_univ j,lt_of_not_ge lt⟩
    have z := lt_of_le_of_lt (le_trans lo size) c
    simp at z
  have fle : finrank K U = finrank K (∀ j, P (t j)) := by
    rw [finrank_pi_fintype]
    refine le_antisymm size ?_
    simpa [all] using lo
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fle).mp inj
  have project (i j) (x : X) (hx : x ∈ L i) (hj : e.coord j x ≠ 0) : P (t j) ≤ P i := by
    intro y hy
    let a : ∀ l, P (t l) := Pi.single j ⟨y,hy⟩
    obtain ⟨f,hf⟩ := sur a
    have fg (l) : f.val (e l) = if l = j then y else 0 := by
      change (g f l).val = _
      rw [hf]
      by_cases h : l = j
      · subst l
        simp [a]
      simp [a,h]
    have fx : f.val x = e.coord j x • y := by
      conv_lhs => rw [← e.sum_repr x]
      simp only [map_sum,map_smul,fg,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Basis.coord_apply]
    apply (P i).smul_mem_iff hj |>.mp
    rw [← fx]
    exact f.property i x hx
  have eq (j) : P (t j) = P δ :=
    Submodule.eq_of_le_of_finrank_le (project δ j w hw (dense j)) (by rw [all]; exact hi' _)
  have dim : finrank K (P δ) = 4 := by rw [← eq 0,all]
  refine ⟨P δ,dim,?_⟩
  intro i
  obtain ⟨x,hx,ne⟩ := (Submodule.ne_bot_iff _).mp (nz i)
  have some : ∃ j, e.coord j x ≠ 0 := by
    by_contra h
    push_neg at h
    apply ne
    apply e.ext_elem
    intro j
    simpa [Basis.coord_apply] using h j
  obtain ⟨j,hj⟩ := some
  rw [← eq j]
  exact (Submodule.eq_of_le_of_finrank_le (project i j x hx hj) (by rw [all]; exact hi' _)).symm

private theorem half24 (R G : Submodule K E)
    (b : E ≃ₗ[K] (E →ₗ[K] K))
    (nd : ∀ x ∈ R, (∀ y ∈ R, b x y = 0) → x = 0)
    (iso : ∀ x ∈ G, ∀ y ∈ G, b x y = 0) :
    2 * finrank K (R ⊓ G : Submodule K E) ≤ finrank K R := by
  let L := G.comap R.subtype
  let f : L →ₗ[K] (R →ₗ[K] K) :=
    { toFun x := (b x.val.val).comp R.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have inj : Function.Injective f := by
    rw [← ker_eq_bot]
    apply bot_unique
    intro x hx
    have z := mem_ker.mp hx
    change x = 0
    apply Subtype.ext
    apply Subtype.ext
    apply nd x.val.val x.val.property
    intro y hy
    exact LinearMap.ext_iff.mp z ⟨y,hy⟩
  have sub : range f ≤ L.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    exact iso x.val.val x.property y.val hy
  have le := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at le
  have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have eq := R.finrank_map_subtype_eq L
  unfold L at eq
  rw [Submodule.map_comap_eq,Submodule.range_subtype] at eq
  rw [eq]
  change 2 * finrank K L ≤ finrank K R
  have t : finrank K L + finrank K L ≤ finrank K R :=
    le_trans (Nat.add_le_add_left le _) sum.le
  omega

private theorem four24 (S R G : Submodule K E) (sub : S ≤ R)
    (dim : finrank K S = 3) (line : finrank K (S ⊓ G : Submodule K E) = 1)
    (bound : finrank K (R ⊓ G : Submodule K E) ≤ 2) :
    finrank K (R ⊓ (S ⊔ G) : Submodule K E) ≤ 4 := by
  have eq : (R ⊓ (S ⊔ G) : Submodule K E) = S ⊔ (R ⊓ G) := by
    apply le_antisymm
    · rintro x ⟨hr,hs⟩
      obtain ⟨s,hs1,g,hg,rfl⟩ := Submodule.mem_sup.mp hs
      have hg' : g ∈ R := by simpa using R.sub_mem hr (sub hs1)
      exact Submodule.mem_sup.mpr ⟨s,hs1,g,⟨hg',hg⟩,rfl⟩
    · exact sup_le (le_inf sub le_sup_left)
        (le_inf inf_le_left (le_trans inf_le_right le_sup_right))
  have d := Submodule.finrank_sup_add_finrank_inf_eq S (R ⊓ G)
  rw [← inf_assoc,inf_eq_left.mpr sub] at d
  rw [eq]
  omega

end Frame

section Maps
variable {I E W : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup W] [Module ℝ W]

/-- Writing a representative of a tangent as an ambient map leaves all
endomorphisms of the image free. This counts them by an injection. -/
private theorem wide24 (C : I → E →ₗ[ℝ] W) (S : Submodule ℝ E) :
    finrank ℝ S * finrank ℝ S + finrank ℝ (tangent22 C S) ≤
    finrank ℝ (oneMaps24 (fun i => (ker (C i)).comap S.subtype)
      (fun i => S ⊔ ker (C i))) := by
  let L := fun i => (ker (C i)).comap S.subtype
  let G := oneMaps24 L (fun i => S ⊔ ker (C i))
  let D := tangent22 C S
  obtain ⟨j, hj⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  have back (q : E ⧸ S) : S.mkQ (j q) = q := LinearMap.ext_iff.mp hj q
  have qzero (x : E) : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero _
  let rep : ((S →ₗ[ℝ] S) × D) →ₗ[ℝ] (S →ₗ[ℝ] E) :=
    { toFun p := S.subtype.comp p.1 + j.comp p.2.val
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_add] }
  have project (p : (S →ₗ[ℝ] S) × D) (x : S) : S.mkQ (rep p x) = p.2.val x := by
    change S.mkQ ((p.1 x).val + j (p.2.val x)) = _
    rw [map_add, back, (qzero _).mpr (p.1 x).property, zero_add]
  have incl : range rep ≤ G := by
    rintro _ ⟨p, rfl⟩
    intro i x hx
    obtain ⟨z,hz,he⟩ := p.2.property i x (mem_ker.mp hx)
    have hz' : rep p x - z ∈ S := by
      rw [← qzero, map_sub, project, he, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, hz', z, hz, sub_add_cancel _ _⟩
  have inj : Function.Injective rep := by
    intro p p' eq
    have h2 : p.2 = p'.2 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      rw [← project p, ← project p', eq]
    apply Prod.ext _ h2
    apply LinearMap.ext
    intro x
    have he := LinearMap.ext_iff.mp eq x
    change (p.1 x).val + j (p.2.val x) = (p'.1 x).val + j (p'.2.val x) at he
    rw [h2] at he
    exact Subtype.ext (add_right_cancel he)
  have bound := Submodule.finrank_mono incl
  rw [finrank_range_of_inj inj, finrank_prod, finrank_linearMap] at bound
  exact bound

set_option maxHeartbeats 1000000 in
/-- Restricting an ambient map to the opposite pairing costs at most
dim(S) dim(T) minus the rank of paired evaluations. Its kernel has all
values in T-perp because the opposite pairing kills them. -/
theorem pairedBound24 (C : I → E →ₗ[ℝ] W) (S T : Submodule ℝ E)
    (b : E ≃ₗ[ℝ] Module.Dual ℝ E) (dim : finrank ℝ S = finrank ℝ T)
    (ortho : ∀ x ∈ S, ∀ y ∈ T, b x y = 0)
    (null : ∀ i x y, C i x = 0 → C i y = 0 → b x y = 0)
    (x : I → S) (y : I → T)
    (hx : ∀ i, C i (x i).val = 0) (hy : ∀ i, C i (y i).val = 0) :
    let R := ker (b.toLinearMap.compl₂ T.subtype)
    finrank ℝ (tangent22 C S) + finrank ℝ (range (pairedEval24 x y)) ≤
      finrank ℝ (oneMaps24 (fun i => (ker (C i)).comap S.subtype)
        (fun i => R ⊓ (S ⊔ ker (C i)))) := by
  intro R
  let L := fun i => (ker (C i)).comap S.subtype
  let wide := oneMaps24 L (fun i => S ⊔ ker (C i))
  let narrow := oneMaps24 L (fun i => R ⊓ (S ⊔ ker (C i)))
  let q := b.toLinearMap.compl₂ T.subtype
  let g : wide →ₗ[ℝ] (S →ₗ[ℝ] Module.Dual ℝ T) :=
    { toFun f := q.comp f.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have incl : range g ≤ ker (pairedEval24 x y) := by
    rintro _ ⟨f,rfl⟩
    apply mem_ker.mpr
    funext i
    change b (f.val (x i)) (y i).val = 0
    obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp (f.property i (x i) (hx i))
    rw [← eq, map_add, LinearMap.add_apply, ortho u hu _ (y i).property,
      null i v _ (mem_ker.mp hv) (hy i), zero_add]
  have inj : Function.Injective (wide.subtype.comp (ker g).subtype) :=
    wide.subtype_injective.comp (ker g).subtype_injective
  have sub : range (wide.subtype.comp (ker g).subtype) ≤ narrow := by
    rintro _ ⟨f, rfl⟩
    intro i u hu
    exact ⟨mem_ker.mpr (LinearMap.ext_iff.mp (mem_ker.mp f.property) u), f.val.property i u hu⟩
  have h := Submodule.finrank_mono sub
  rw [finrank_range_of_inj inj] at h
  have h' := Submodule.finrank_mono incl
  have he := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := (S →ₗ[ℝ] Module.Dual ℝ T)) (V₂ := I → ℝ) (pairedEval24 x y)
  change _ = finrank ℝ (S →ₗ[ℝ] Module.Dual ℝ T) at he
  rw [finrank_linearMap, Subspace.dual_finrank_eq, ← dim] at he
  have gg := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := wide) (V₂ := S →ₗ[ℝ] Module.Dual ℝ T) g
  have w : finrank ℝ S * finrank ℝ S + finrank ℝ (tangent22 C S) ≤ finrank ℝ wide :=
    wide24 C S
  change _ ≤ finrank ℝ narrow
  omega

end Maps
private theorem perp24 (b : Pair23) (T : Submodule ℝ Space23)
    (nd : ∀ x ∈ T, (∀ y ∈ T, b x y = 0) → x = 0)
    (t3 : finrank ℝ T = 3) :
    let R := ker (b.toLinearMap.compl₂ T.subtype)
    finrank ℝ R = 5 ∧ (∀ x ∈ R, (∀ y ∈ R, b x y = 0) → x = 0) := by
  intro R
  let q : Space23 →ₗ[ℝ] Module.Dual ℝ T := b.toLinearMap.compl₂ T.subtype
  have inj : Function.Injective (q.comp T.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    apply Subtype.ext
    apply nd x.val x.property
    intro y hy
    exact LinearMap.ext_iff.mp h ⟨y, hy⟩
  have onto : Function.Surjective (q.comp T.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  have sur : Function.Surjective q := by
    intro f
    obtain ⟨u, hu⟩ := onto f
    exact ⟨u.val, hu⟩
  constructor
  · have eq := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
      (V := Space23) (V₂ := Module.Dual ℝ T) q
    rw [range_eq_top.mpr sur, finrank_top, Subspace.dual_finrank_eq, t3] at eq
    have eight : finrank ℝ Space23 = 8 := by simp [Space23,Slots23]
    change finrank ℝ (ker q) = 5
    omega
  · intro x hx hg
    apply b.injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    obtain ⟨u,hu⟩ := onto (q y)
    have hy : y - u.val ∈ R := by
      change q (y - u.val) = 0
      rw [map_sub, sub_eq_zero]
      exact hu.symm
    have h1 := hg _ hy
    have h2 : b x u.val = 0 := LinearMap.ext_iff.mp (mem_ker.mp hx) u
    rw [map_sub, h2, sub_zero] at h1
    exact h1

/-- The balance identity fixes every slice when the count is sharp.
In particular a zero slice is allowed at the start of the argument. -/
private theorem squeeze24 {k : ℕ} (hk : 4 ≤ k)
    (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 1)
    (D d R m : ℕ) (hd : 0 < d) (he : D + k*3 + ∑ i, a i = 2*k*3 + d)
    (r : 6 ≤ R) (rr : k = 4 → 7 ≤ R) (lo : D + R ≤ m) (hi : m ≤ 12) :
    (∀ i, a i = 1) ∧ 12 ≤ m := by
  have cnt : ∑ _ : Fin (2*k), (1 : ℕ) = 2*k := by simp
  have le : ∑ i, a i ≤ 2*k :=
    le_trans (Finset.sum_le_sum (fun i _ => ha i)) cnt.le
  constructor
  · intro i
    by_contra bad
    have t : ∑ i, a i < ∑ _ : Fin (2*k), (1 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => ha j) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (ha i) bad⟩
    omega
  · omega

set_option maxHeartbeats 2000000 in
theorem endClaim : EndClaim := by
  classical
  intro k hk H J C b _ null A B twin da nda ndb frame R r rr
  let S := range A
  let T := range B
  let U := ker (b.toLinearMap.compl₂ T.subtype)
  let L := fun i => (ker (C i)).comap S.subtype
  let P := fun i => U ⊓ (S ⊔ ker (C i))
  let x := fun i => A.rangeRestrict (H i)
  let y := fun i => B.rangeRestrict (J i)
  let a := fun i => finrank ℝ (S ⊓ ker (C i) : Submodule ℝ Space23)
  let D := finrank ℝ (tangent22 C S)
  let d := finrank ℝ (ker (incidence C H))
  let m := finrank ℝ (oneMaps24 L P)
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have eqST : finrank ℝ S = finrank ℝ T := twin.2.2.2.2.2.1
  have db : finrank ℝ T = 3 := eqST.symm.trans da
  have orth : ∀ u ∈ S, ∀ v ∈ T, b u v = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact (twin.2.2.2.2.2.2.2.2 b null).1 A ia.1 u v
  have sub : S ≤ U := by
    intro u hu
    apply mem_ker.mpr
    apply LinearMap.ext
    intro v
    exact orth u hu v.val v.property
  have lo : D + R ≤ m := pairedBound24 C S T b eqST orth null x y ia.1 ib.1
  have small (i) : a i ≤ 1 := by
    have h := half24 S (ker (C i)) b nda (fun u hu v hv => null i u v hu hv)
    change 2 * a i ≤ finrank ℝ (range A) at h
    omega
  obtain ⟨du,ndu⟩ := perp24 b T ndb db
  have slice (i) : a i = finrank ℝ (L i) := by
    have e := S.finrank_map_subtype_eq (L i)
    unfold L at e
    rw [Submodule.map_comap_eq, Submodule.range_subtype] at e
    exact e
  have upper (i) (h : L i ≠ ⊥) : finrank ℝ (P i) ≤ 4 := by
    have pos : 0 < finrank ℝ (L i) :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h)
    have sl : a i = 1 := le_antisymm (small i) (by rw [slice]; exact pos)
    have h2 := half24 U (ker (C i)) b ndu (fun u hu v hv => null i u v hu hv)
    change finrank ℝ U = 5 at du
    have arithmetic (n t : ℕ) (u : 2 * n ≤ t) (v : t = 5) : n ≤ 2 := by omega
    exact four24 S U (ker (C i)) sub da sl (arithmetic _ _ h2 du)
  obtain ⟨e,be,i,coord⟩ := frame
  have sel (j) : ∃ l, e j ∈ L l := by
    obtain ⟨l,hl⟩ := be j
    refine ⟨l,?_⟩
    rw [← hl]
    exact ia.1 l
  obtain ⟨hi,common⟩ := frame24 L P upper ⟨e, sel, i, x i, ia.1 i, coord⟩
  have nz : A ≠ 0 := by
    intro az
    rw [az,range_zero,finrank_bot] at da
    contradiction
  have hd : 0 < d := by
    apply (finrank_pos_iff (R := ℝ) (M := ker (incidence C H))).mpr
    apply Submodule.nontrivial_iff_ne_bot.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨A,mem_ker.mpr (funext ia.1),nz⟩
  have bal := ia.2.2.2.2.1
  rw [finrank_pi,Fintype.card_fin,Fintype.card_fin,da] at bal
  obtain ⟨all,large⟩ := squeeze24 hk a small D d R m hd bal r rr lo hi
  have lines (l) : L l ≠ ⊥ := by
    intro hl
    have sl := slice l
    rw [all,hl,finrank_bot] at sl
    contradiction
  obtain ⟨Z,dz,same⟩ := common lines large
  have bad : ¬ Function.Injective A := by
    intro inj
    rw [finrank_range_of_inj inj,finrank_pi,Fintype.card_fin] at da
    omega
  have smaller : Z ≤ range A := by
    intro z hz
    apply (ia.2.2.2.2.2.2.2 bad z).mpr
    intro l
    have hz' : z ∈ P l := by rw [same]; exact hz
    exact hz'.2
  have := Submodule.finrank_mono smaller
  rw [dz, da] at this
  omega

end F24
