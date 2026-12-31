import One22Target

noncomputable section
open Module LinearMap F18 F19 F21
open scoped Finset
namespace F22

private theorem oneSpan {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (dim : finrank K V = 4) (H : Fin 8 → V)
    (fs : fullSpark21 (K := K) 4 H) :
    Submodule.span K (Set.range H) = ⊤ := by
  obtain ⟨s,_,c⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ #(Finset.univ : Finset (Fin 8)) by decide)
  letI : Nonempty ↥s := (Finset.card_pos.mp (show 0 < #s by omega)).to_subtype
  have h := (fs s c.le).span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_coe,c,dim])
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (Set.mem_range_self (i : Fin 8))

set_option maxHeartbeats 800000 in
theorem oneFrameClaim : OneFrameClaim := by
  classical
  intro K V X _ _ _ _ _ _ _ dV dX H A fs sur
  have span : Submodule.span K (Set.range (A ∘ H)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span,oneSpan dV H fs,Submodule.map_top,
        range_eq_top.mpr sur]
  obtain ⟨f,p,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (A ∘ H))
  have cnt : finrank K (Submodule.span K (Set.range (A ∘ H))) = 3 := by
    rw [span,finrank_top,dX]
  let a := (finCongr cnt).symm
  let h := ind.comp a a.injective
  have size : Fintype.card (Fin 3) = finrank K X := by rw [Fintype.card_fin,dX]
  let e := basisOfLinearIndependentOfCardEqFinrank h size
  have pos (j) : ∃ i, A (H i) = e j := by
    rw [show e j = f (a j) from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h size) j]
    exact p (a j)
  refine ⟨e,pos,?_⟩
  let r (i : Fin 8) := #{j | e.coord j (A (H i)) = 0}
  have sparse (j) : #{i | e.coord j (A (H i)) = 0} ≤ 3 := by
    by_contra bad
    obtain ⟨s,sub,c⟩ := Finset.exists_subset_card_eq (show 4 ≤
      #{i | e.coord j (A (H i)) = 0} by omega)
    letI : Nonempty ↥s := (Finset.card_pos.mp (show 0 < #s by omega)).to_subtype
    have top := (fs s c.le).span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_coe,c,dV])
    have z : Submodule.span K (Set.range (fun i : s => H i)) ≤ ker ((e.coord j).comp A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_ker.mpr (Finset.mem_filter.mp (sub i.property)).2
    rw [top] at z
    obtain ⟨v,hv⟩ := sur (e j)
    have kill := mem_ker.mp (z (Submodule.mem_top : v ∈ (⊤ : Submodule K V)))
    simp [hv,Basis.coord_apply] at kill
  have upper : ∑ i, r i ≤ 9 := by
    calc
      ∑ i, r i = ∑ j, #{i | e.coord j (A (H i)) = 0} := by
        have c : ∑ i, ∑ j, (if e.coord j (A (H i)) = 0 then 1 else 0 : ℕ) =
                ∑ j, ∑ i, (if e.coord j (A (H i)) = 0 then 1 else 0 : ℕ) :=
          Finset.sum_comm
        simpa only [Finset.sum_boole,Nat.cast_id] using c
      _ ≤ ∑ _ : Fin 3, (3 : ℕ) := Finset.sum_le_sum (fun j _ => sparse j)
      _ = 9 := by simp
  by_contra bad
  push_neg at bad
  choose t ht using pos
  have inj : Function.Injective t := fun i j eq =>
    e.injective (by rw [← ht i, ← ht j,eq])
  let s := Finset.univ.image t
  have ct : #s = 3 := by
    unfold s
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have lo (i : Fin 8) : (1 : ℕ) + (if i ∈ s then 1 else 0) ≤ r i := by
    split
    · rename_i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      have sub : Finset.univ.erase j ⊆ Finset.univ.filter (fun l => e.coord l (A (H (t j))) = 0) := by
        intro l hl
        have ne := (Finset.mem_erase.mp hl).1
        simp [ht,Basis.coord_apply,ne]
      have b := Finset.card_le_card sub
      simpa [r] using b
    · obtain ⟨j,hj⟩ := bad i
      exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  have total := le_trans (Finset.sum_le_sum (fun i _ => lo i)) upper
  rw [Finset.sum_add_distrib,Finset.sum_boole] at total
  simp [ct] at total

set_option maxHeartbeats 800000 in
theorem oneCommonClaim : OneCommonClaim := by
  classical
  intro K X E _ _ _ _ _ _ _ L P nz hi frame lo
  obtain ⟨e,h,δ,w,hw,dense⟩ := frame
  choose t ht using h
  let U := oneMaps22 L P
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
  have all (j) : finrank K (P (t j)) = 4 := by
    refine le_antisymm (hi _) ?_
    by_contra lt
    have c : ∑ j, finrank K (P (t j)) < ∑ _ : Fin 3, (4 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hi _)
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
    Submodule.eq_of_le_of_finrank_le (project δ j w hw (dense j)) (by rw [all]; exact hi _)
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
  exact (Submodule.eq_of_le_of_finrank_le (project i j x hx hj) (by rw [all]; exact hi _)).symm

variable {K V E W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private theorem oneFive (R G : Submodule K E) (dim : finrank K R = 5)
    (b : E ≃ₗ[K] (E →ₗ[K] K))
    (nd : ∀ x ∈ R, (∀ y ∈ R, b x y = 0) → x = 0)
    (iso : ∀ x ∈ G, ∀ y ∈ G, b x y = 0) :
    finrank K (R ⊓ G : Submodule K E) ≤ 2 := by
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
  change finrank K L ≤ 2
  have t : finrank K L + finrank K L ≤ 5 :=
    le_trans (Nat.add_le_add_left le _) (sum.trans dim).le
  omega

private theorem oneFour (S R G : Submodule K E) (sub : S ≤ R)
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

omit [FiniteDimensional K E] [FiniteDimensional K W] in
private theorem oneSlice (A : V →ₗ[K] E) (C : E →ₗ[K] W)
    (dim : finrank K V = 4) (dA : finrank K (range A) = 3)
    (line : finrank K (range A ⊓ ker C : Submodule K E) = 1) :
    finrank K (ker (C.comp A)) = 2 := by
  have u := (C.comp (range A).subtype).finrank_range_add_finrank_ker
  rw [range_comp,Submodule.range_subtype,ker_comp] at u
  have v := (C.comp A).finrank_range_add_finrank_ker
  rw [range_comp] at v
  have g := (range A).finrank_map_subtype_eq ((ker C).comap (range A).subtype)
  rw [Submodule.map_comap_eq,Submodule.range_subtype,line] at g
  omega

/- Factoring slot covectors as in F21 Frame21. -/
omit [FiniteDimensional K E] [FiniteDimensional K W] in
private theorem oneThrough (C : E →ₗ[K] W) (l : E →ₗ[K] K)
    (h : ∀ z, C z = 0 → l z = 0) : ∃ g : W →ₗ[K] K, ∀ z, g (C z) = l z := by
  obtain ⟨s,hs⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  obtain ⟨p,hp⟩ := (range C).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (range C).subtype_injective)
  refine ⟨l.comp (s.comp p),?_⟩
  intro z
  change l (s (p (C z))) = l z
  rw [show p (C z) = C.rangeRestrict z from LinearMap.ext_iff.mp hp (C.rangeRestrict z)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (C.rangeRestrict z))

omit [FiniteDimensional K W] in
private theorem oneFeasible (C : Fin 8 → E →ₗ[K] W) (H : Fin 8 → V) (A : V →ₗ[K] E)
    (w : Fin 8 → W →ₗ[K] K) (R D : Submodule K E)
    (dim : finrank K V = 4) (fs : fullSpark21 (K := K) 4 H)
    (hs : ∀ x, x ∈ R ↔ ∀ i, w i (C i x) = 0)
    (hd : finrank K D = 4) (same : ∀ i, (R ⊓ (range A ⊔ ker (C i)) : Submodule K E) = D) :
    finrank K (feasible21 C H A w) = 16 := by
  let f : (V →ₗ[K] D) →ₗ[K] (V →ₗ[K] E) :=
    { toFun Y := D.subtype.comp Y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro x y eq
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.ext_iff.mp eq v)
  have eq : feasible21 C H A w = range f := by
    apply le_antisymm
    · intro Y hY
      have all : Submodule.span K (Set.range H) ≤ D.comap Y := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change Y (H i) ∈ D
        rw [← same i]
        refine ⟨(hs _).mpr (hY.1 _),?_⟩
        obtain ⟨v,hv⟩ := hY.2 i
        refine Submodule.mem_sup.mpr ⟨A v,⟨v,rfl⟩,Y (H i)-A v, mem_ker.mpr ?_,?_⟩
        · change C i (A v) = C i (Y (H i)) at hv
          rw [map_sub,hv,sub_self]
        abel
      rw [oneSpan dim H fs] at all
      exact ⟨Y.codRestrict D (fun v => all (Submodule.mem_top : v ∈ (⊤ : Submodule K V))),rfl⟩
    rintro _ ⟨Y,rfl⟩
    constructor
    · intro v
      apply (hs _).mp
      exact ((same 0).ge (Y v).property).1
    intro i
    have t := (same i).ge (Y (H i)).property
    obtain ⟨_,⟨v,rfl⟩,z,hz,h⟩ := Submodule.mem_sup.mp t.2
    exact ⟨v,show C i (A v) = C i (Y (H i)).val by rw [← h,map_add,mem_ker.mp hz,add_zero]⟩
  rw [eq,finrank_range_of_inj inj,← ((finBasis K V).constr (M' := D) K).finrank_eq,finrank_pi_fintype]
  simp [hd,dim]

set_option maxHeartbeats 1300000 in
theorem oneGaleClaim : OneGaleClaim := by
  classical
  intro K V E W _ _ _ _ _ _ _ _ _ _ _ _ dim dE C H J A B b mx fs orth sp null ha hb da db slot
  intro S R L P nd many
  let l : Fin 8 → E →ₗ[K] K := fun i => b.toLinearMap.flip (B (J i))
  have hd (i) (z) (h : C i z = 0) : l i z = 0 := null i z _ h (hb i)
  have co (M : V →ₗ[K] E) : ∑ i, l i (M (H i)) = 0 :=
    orth ((b.toLinearMap.comp M).compl₂ B)
  have ann := F18.cokernelClaim C H mx A l ha hd co
  choose w hw using fun i => oneThrough (C i) (l i) (hd i)
  have hw' (M : V →ₗ[K] E) : ∑ i, w i (C i (M (H i))) = 0 := by
    simp_rw [hw]
    exact co M
  have sat (x : E) : x ∈ R ↔ ∀ i, w i (C i x) = 0 := by
    simp_rw [hw]
    change b x ∈ (range B).dualAnnihilator ↔ _
    rw [Submodule.mem_dualAnnihilator]
    refine ⟨fun h i => h _ ⟨J i,rfl⟩,?_⟩
    rintro h _ ⟨v,rfl⟩
    have incl : Submodule.span K (Set.range J) ≤ ker ((b x).comp B) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    rw [sp] at incl
    exact incl (Submodule.mem_top : v ∈ (⊤ : Submodule K V))
  have sub : S ≤ R := by
    rintro _ ⟨v,rfl⟩
    apply (sat _).mpr
    simp_rw [hw]
    exact fun i => ann i v
  have r5 : finrank K R = 5 := by
    have inj : Function.Injective (b.toLinearMap.comp R.subtype) :=
      b.injective.comp R.subtype_injective
    have eq := finrank_range_of_inj inj
    rw [range_comp,Submodule.range_subtype] at eq
    unfold R at eq
    have top : range b.toLinearMap = ⊤ := range_eq_top.mpr b.surjective
    rw [Submodule.map_comap_eq,top,top_inf_eq] at eq
    have size := Subspace.finrank_add_finrank_dualAnnihilator_eq (range B)
    rw [db,eq,dE] at size
    exact Nat.add_left_cancel size
  have upper (i) : finrank K (P i) ≤ 4 :=
    oneFour S R (ker (C i)) sub da (slot i)
      (oneFive R (ker (C i)) r5 b nd (fun x hx y hy => null i x y hx hy))
  have nz (i) : L i ≠ ⊥ := by
    have eq := S.finrank_map_subtype_eq (L i)
    unfold L at eq
    rw [Submodule.map_comap_eq,Submodule.range_subtype] at eq
    intro hz
    have zero : finrank K (L i) = 0 := by rw [hz,finrank_bot]
    exact one_ne_zero ((slot i).symm.trans (eq.trans zero))
  obtain ⟨e,be,i,coord⟩ := oneFrameClaim dim da H A.rangeRestrict fs
    (range_eq_top.mp A.range_rangeRestrict)
  have sel (j) : ∃ i, e j ∈ L i := by
    obtain ⟨a,h⟩ := be j
    refine ⟨a,?_⟩
    rw [← h]
    exact ha a
  obtain ⟨D,dd,same⟩ := oneCommonClaim L P nz upper
    ⟨e,sel,i,A.rangeRestrict (H i),ha i,coord⟩ many
  have eq := oneFeasible C H A w R D dim fs sat dd same
  have sl (i) : finrank K (ker ((C i).comp A)) = 2 := oneSlice A (C i) dim da (slot i)
  obtain ⟨Ω,alt,_,ev,rank,_⟩ := oddClaim C H mx A w ha hw'
  have full : finrank K (Fin 8 → V) = 32 := by rw [finrank_pi_fintype]; simp [dim]
  simp only [eq,sl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,full] at rank
  have fin : finrank K (range Ω) = finrank K (ker (incidence C H)) := by omega
  rw [fin] at ev
  refine ⟨Ω,alt,fin,ev,?_⟩
  obtain ⟨j,hj⟩ := ev
  omega

end F22
