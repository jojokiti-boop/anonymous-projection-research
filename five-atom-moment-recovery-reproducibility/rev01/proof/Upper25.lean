import Upper25Target
import ThreeCost25
import Outside25
open Module LinearMap
noncomputable section
namespace F25

section Planes
variable {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {x : Fin (2*k) → X} {L : Fin (2*k) → Submodule ℝ X} {q : X ≃ₗ[ℝ] Dual ℝ X}
  {u v i j : Fin (2*k)}

private theorem sumDim25 {U V : Submodule ℝ X} (dis : Disjoint U V) :
    finrank ℝ (U ⊔ V : Submodule ℝ X) = finrank ℝ U + finrank ℝ V := by
  have e := U.finrank_sup_add_finrank_inf_eq V
  rwa [disjoint_iff.mp dis, finrank_bot, Nat.add_zero] at e

private theorem full25 {U V : Submodule ℝ X} (dx : finrank ℝ X = 4)
    (du : finrank ℝ U = 2) (dv : finrank ℝ V = 2) (dis : Disjoint U V) : U ⊔ V = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [sumDim25 dis, du, dv, dx]

private theorem crossSplit25 (dis : Disjoint (L u) (L v)) (hi : cross25 L u v i) :
    (L i ⊓ L u) ⊔ (L i ⊓ L v) = L i := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  have d := dis.mono (inf_le_right : L i ⊓ L u ≤ L u) (inf_le_right : L i ⊓ L v ≤ L v)
  rw [sumDim25 d, hi.1, hi.2.1, hi.2.2]

/-- A nonzero mark in U determines the crossing plane. Its intersection
with V is the annihilator in V of the chosen mark. -/
private theorem crossUnique25 (side : Side25 k x L q) (du : finrank ℝ (L u) = 2)
    (dis : Disjoint (L u) (L v)) (hi : cross25 L u v i) (hj : cross25 L u v j)
    (a : L u) (nz : a ≠ 0) (ai : a.val ∈ L i) (aj : a.val ∈ L j) : L i = L j := by
  let A := Submodule.span ℝ ({a.val} : Set X)
  let B := L v ⊓ ker (q a.val)
  have avo : a.val ≠ 0 := fun e => nz (Subtype.ext e)
  have da : finrank ℝ A = 1 := finrank_span_singleton avo
  have ub : L u ⊔ B ≤ ker (q a.val) := by
    refine sup_le ?_ inf_le_right
    exact fun z hz => mem_ker.mpr (side.nul u _ a.property z hz)
  have db : finrank ℝ B ≤ 1 := by
    have d := Submodule.finrank_mono ub
    rw [sumDim25 (dis.mono le_rfl (show B ≤ L v from inf_le_left)),du] at d
    have hq : q a.val ≠ 0 := fun e => avo (q.injective (e.trans (map_zero q).symm))
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hq
    rw [side.dim] at h
    omega
  have fixed (l) (hl : cross25 L u v l) (al : a.val ∈ L l) : L l = A ⊔ B := by
    have ua : A ≤ L l ⊓ L u :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨al,a.property⟩)
    have vb : L l ⊓ L v ≤ B :=
      fun z hz => ⟨hz.2,mem_ker.mpr (side.nul l _ al z hz.1)⟩
    have ea := Submodule.eq_of_le_of_finrank_le ua (hl.2.1.trans da.symm).le
    have eb := Submodule.eq_of_le_of_finrank_le vb (db.trans hl.2.2.ge)
    exact (crossSplit25 dis hl).symm.trans (congrArg₂ (· ⊔ ·) ea.symm eb)
  exact (fixed i hi ai).trans (fixed j hj aj).symm

private theorem crossMarks25 {I : Type} (side : Side25 k x L q)
    (du : finrank ℝ (L u) = 2) (dis : Disjoint (L u) (L v))
    (r : I → Fin (2*k)) (hr : ∀ a, cross25 L u v (r a))
    (diff : ∀ a b, L (r a) = L (r b) → a = b) :
    ∃ e : I → L u, (∀ a, (e a).val ∈ L (r a)) ∧ (∀ a, e a ≠ 0) ∧
      (∀ a b, ∀ c : ℝ, e a = c • e b → a = b) := by
  have get (a : I) : ∃ w : L u, w.val ∈ L (r a) ∧ w ≠ 0 := by
    have h : L (r a) ⊓ L u ≠ ⊥ := by
      intro e
      have bad := (hr a).2.1
      rw [e, finrank_bot] at bad
      contradiction
    obtain ⟨w,hw,nw⟩ := (Submodule.ne_bot_iff _).mp h
    exact ⟨⟨w,hw.2⟩,hw.1,fun e => nw (congrArg Subtype.val e)⟩
  choose e he nz using get
  refine ⟨e,he,nz,?_⟩
  intro a b c eq
  apply diff
  apply crossUnique25 side du dis (hr a) (hr b) (e a) (nz a) (he a)
  rw [eq]
  exact (L (r b)).smul_mem c (he b)

end Planes

section Restriction
variable {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  {x : Fin (2*k) → X} {L : Fin (2*k) → Submodule ℝ X} {q : X ≃ₗ[ℝ] Dual ℝ X}
  {y : Fin (2*k) → Y} {M : Fin (2*k) → Submodule ℝ Y} {t : Y ≃ₗ[ℝ] Dual ℝ Y}
  {D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)}
  {u v i j : Fin (2*k)}

private def offDiag25 (D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ))
    (U : Submodule ℝ X) (W : Submodule ℝ Y) :
    D →ₗ[ℝ] (U →ₗ[ℝ] W →ₗ[ℝ] ℝ) where
  toFun g := g.val.compl₁₂ U.subtype W.subtype
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [FiniteDimensional ℝ X] in
private theorem disjointMove25 (link : Link25 k x y L M D)
    (d : Disjoint (L i) (L j)) : Disjoint (M i) (M j) := by
  rw [disjoint_iff, ← Submodule.finrank_eq_zero, ← link.meet, disjoint_iff.mp d, finrank_bot]

omit [FiniteDimensional ℝ Y] in
private theorem eqMove25 (link : Link25 k x y L M D)
    (e : M i = M j) : L i = L j := by
  have di : finrank ℝ (L i) = finrank ℝ (L i ⊓ L j : Submodule ℝ X) := by
    rw [link.same,link.meet,e,inf_idem]
  have dj : finrank ℝ (L j) = finrank ℝ (L i ⊓ L j : Submodule ℝ X) := by
    rw [link.same,link.meet,e,inf_idem]
  exact (Submodule.eq_of_le_of_finrank_le inf_le_left di.le).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right dj.le)

set_option maxHeartbeats 600000 in
private theorem blockRank25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (link : Link25 k x y L M D) (du : finrank ℝ (L u) = 2)
    (dv : finrank ℝ (L v) = 2) (dis : Disjoint (L u) (L v)) :
    finrank ℝ (range (offDiag25 D (L u) (M v))) + q25 L u v ≤ 4 := by
  classical
  let s := Finset.univ.filter (cross25 L u v)
  have sub : q25 L u v ≤ (s.image L).card := min_le_right _ _
  obtain ⟨p,hp,cp⟩ := Finset.exists_subset_card_eq sub
  have get (a : p) : ∃ i, cross25 L u v i ∧ L i = a.val := by
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (hp a.property)
    exact ⟨i,(Finset.mem_filter.mp hi).2,eq⟩
  choose r hr er using get
  have diff (a b : p) (e : L (r a) = L (r b)) : a = b :=
    Subtype.ext ((er a).symm.trans (e.trans (er b)))
  have hr' (a : p) : cross25 M v u (r a) := by
    unfold cross25
    rw [← link.same,← link.meet,← link.meet]
    exact ⟨(hr a).1,(hr a).2.2,(hr a).2.1⟩
  have dm := (link.same v).symm.trans dv
  obtain ⟨a,ha,na,da⟩ := crossMarks25 sx du dis r hr diff
  obtain ⟨b,hb,nb,db⟩ := crossMarks25 sy dm (disjointMove25 link dis).symm r hr'
    (fun i j e => diff i j (eqMove25 link e))
  have size : Fintype.card p ≤ 3 := by
    rw [Fintype.card_coe,cp]
    exact min_le_left _ _
  have van (g : D) (l : p) : offDiag25 D (L u) (M v) g (a l) (b l) = 0 :=
    link.van g.val g.property (r l) _ (ha l) _ (hb l)
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℝ
  have bound := threeCostClaim (D := ↥D) (X := ↥(L u)) (Y := ↥(M v)) size a b na nb da db (offDiag25 D (L u) (M v))
    van
  rw [Fintype.card_coe,cp,du,dm] at bound
  exact bound

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem shift25 (link : Link25 k x y L M D)
    (xt : L u ⊔ L v = ⊤) (yt : M u ⊔ M v = ⊤)
    (g : ker (offDiag25 D (L u) (M v))) (a a' : X) (b b' : Y)
    (ha : a - a' ∈ L u) (hb : b - b' ∈ M v) :
    g.val.val a b = g.val.val a' b' := by
  have off (z : X) (hz : z ∈ L u) (w : Y) (hw : w ∈ M v) : g.val.val z w = 0 :=
    LinearMap.ext_iff.mp (LinearMap.ext_iff.mp (mem_ker.mp g.property) ⟨z,hz⟩) ⟨w,hw⟩
  have left : g.val.val (a - a') b = 0 := by
    have hm : b ∈ M u ⊔ M v := by rw [yt]; exact Submodule.mem_top
    obtain ⟨r,hr,s,hs,eq⟩ := Submodule.mem_sup.mp hm
    rw [← eq,map_add,off _ ha _ hs,add_zero]
    exact link.van _ g.val.property u _ ha _ hr
  have right : g.val.val a' (b - b') = 0 := by
    have hl : a' ∈ L u ⊔ L v := by rw [xt]; exact Submodule.mem_top
    obtain ⟨r,hr,s,hs,eq⟩ := Submodule.mem_sup.mp hl
    rw [← eq,map_add,LinearMap.add_apply,off _ hr _ hb,zero_add]
    exact link.van _ g.val.property v _ hs _ hb
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at left
  rw [map_sub,sub_eq_zero] at right
  exact left.trans right

omit [FiniteDimensional ℝ X] in
private theorem representative25 {U V : Submodule ℝ X} (top : U ⊔ V = ⊤) (a : X) :
    ∃ b : V, a - b.val ∈ U := by
  have hm : a ∈ U ⊔ V := by rw [top]; exact Submodule.mem_top
  obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hm
  exact ⟨⟨s,hs⟩,by change r+s-s ∈ U; rwa [add_sub_cancel_right]⟩

omit [FiniteDimensional ℝ X] in
private theorem chooseDistinct25 {U V : Submodule ℝ X} (top : U ⊔ V = ⊤)
    (a : Fin 3 → X) (out : ∀ i, a i ∉ U)
    (distinct : ∀ i j, ∀ c : ℝ, a i - c • a j ∈ U → i = j) :
    ∃ e : Fin 3 → V, (∀ i, a i - (e i).val ∈ U) ∧ (∀ i, e i ≠ 0) ∧
      (∀ i j, ∀ c : ℝ, e i = c • e j → i = j) := by
  choose e he using fun i => representative25 top (a i)
  refine ⟨e,he,?_,?_⟩
  · intro i hi
    apply out i
    simpa [hi] using he i
  · intro i j c eq
    apply distinct i j c
    have h := U.sub_mem (he i) (U.smul_mem c (he j))
    rw [eq,Submodule.coe_smul_of_tower,smul_sub,sub_sub_sub_cancel_right] at h
    exact h


omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem secondInjective25 (link : Link25 k x y L M D)
    (xt : L u ⊔ L v = ⊤) (yt : M u ⊔ M v = ⊤)
    {P : Submodule ℝ X} {Q : Submodule ℝ Y}
    (xp : L u ⊔ P = ⊤) (yq : M v ⊔ Q = ⊤) :
    Function.Injective ((offDiag25 D P Q).comp (ker (offDiag25 D (L u) (M v))).subtype) := by
  intro f g e
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  obtain ⟨a',ha⟩ := representative25 xp a
  obtain ⟨b',hb⟩ := representative25 yq b
  have eq : f.val.val a'.val b'.val = g.val.val a'.val b'.val :=
    LinearMap.ext_iff.mp (LinearMap.ext_iff.mp e a') b'
  exact (shift25 link xt yt f _ _ _ _ ha hb).trans
    (eq.trans (shift25 link xt yt g _ _ _ _ ha hb).symm)

set_option maxHeartbeats 800000 in
private theorem kernelUpper25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (link : Link25 k x y L M D) (du : finrank ℝ (L u) = 2)
    (dv : finrank ℝ (L v) = 2) (dis : Disjoint (L u) (L v)) :
    finrank ℝ (ker (offDiag25 D (L u) (M v))) + eps25 L u v ≤ 1 := by
  have mu := (link.same u).symm.trans du
  have mv := (link.same v).symm.trans dv
  have xt := full25 sx.dim du dv dis
  have yt := full25 sy.dim mu mv (disjointMove25 link dis)
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℝ
  let K := ker (offDiag25 D (L u) (M v))
  letI : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℝ
  unfold eps25
  split
  · rename_i third
    obtain ⟨i,di,iu,iv⟩ := third
    have topX := full25 sx.dim du di iu.symm
    have topY := full25 sy.dim mv ((link.same i).symm.trans di) (disjointMove25 link iv).symm
    have inj := secondInjective25 link xt yt topX topY
    have eq : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro f hf
      have z : (⟨f,hf⟩ : K) = 0 := by
        apply inj
        rw [map_zero]
        apply LinearMap.ext
        intro a
        apply LinearMap.ext
        intro b
        exact link.van f.val f.property i _ a.property _ b.property
      change f = 0
      exact congrArg Subtype.val z
    change finrank ℝ K + 1 ≤ 1
    rw [eq,finrank_bot]
  · obtain ⟨r,out,distinct,distinct'⟩ := outsideClaim x L q sx u v du dv dis
    have yt' : M v ⊔ M u = ⊤ := (sup_comm _ _).trans yt
    obtain ⟨a,ha,na,da⟩ := chooseDistinct25 xt (fun j => x (r j)) (fun j => (out j).1) distinct
    obtain ⟨b,hb,nb,db⟩ := chooseDistinct25 yt' (fun j => y (r j))
      (fun j h => (out j).2 ((link.test v _).mpr h)) (by
        intro j l c hc
        obtain ⟨d,hd⟩ := (link.prop v (r j) (r l)).mpr ⟨c,hc⟩
        exact distinct' j l d hd)
    let f := (offDiag25 D (L v) (M u)).comp K.subtype
    have inj : Function.Injective f := secondInjective25 link xt yt xt yt'
    have van (g : K) (j) : f g (a j) (b j) = 0 := by
      exact (shift25 link xt yt g _ _ _ _ (ha j) (hb j)).symm.trans
        (link.van _ g.val.property _ _ (sx.mem (r j)) _ (sy.mem (r j)))
    have bound := threeCostClaim (D := ↥K) (X := ↥(L v)) (Y := ↥(M u))
      (Fintype.card_fin 3).le a b na nb da db f van
    rw [finrank_range_of_inj inj,Fintype.card_fin,dv,mu] at bound
    change finrank ℝ K + 0 ≤ 1
    omega

end Restriction

set_option maxHeartbeats 600000 in
theorem upperClaim : UpperClaim := by
  intro k _ X Y _ _ _ _ _ _ x y L M q t D sx sy link u v du dv dis
  have a := blockRank25 sx sy link du dv dis
  have b := kernelUpper25 sx sy link du dv dis
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℝ
  have e := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥D)
    (V₂ := L u →ₗ[ℝ] M v →ₗ[ℝ] ℝ) (offDiag25 D (L u) (M v))
  rw [← e]
  omega

end F25
