import Generic20Target
import Mathlib.Tactic.Ring
open F18 F19 LinearMap Submodule
noncomputable section
namespace F20
open scoped Classical
variable {k m : ℕ}
private abbrev D (k m) := Fin m → Fin k → ℝ
private def poly (f : D k m → ℝ) : Prop :=
  ∃ p : MvPolynomial (Vars k m) ℚ, ∀ H, f H = atArray H p

private theorem pc (a : ℚ) : poly (fun _ : D k m => (a : ℝ)) :=
  ⟨MvPolynomial.C a,fun H => (MvPolynomial.eval₂Hom_C (Rat.castHom ℝ) (Function.uncurry H) a).symm⟩
private theorem px (j : Fin m) (i : Fin k) : poly (fun H : D k m => H j i) :=
  ⟨MvPolynomial.X (j,i),fun H => (MvPolynomial.eval₂Hom_X' (Rat.castHom ℝ) (Function.uncurry H) (j,i)).symm⟩

private theorem pm {f g : D k m → ℝ} (hf : poly f) (hg : poly g) :
    poly (fun H => f H * g H) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun H => by simp only [hp,hq,map_mul]⟩

private theorem ps {f g : D k m → ℝ} (hf : poly f) (hg : poly g) :
    poly (fun H => f H - g H) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun H => by simp only [hp,hq,map_sub]⟩

private theorem pa {f g : D k m → ℝ} (hf : poly f) (hg : poly g) :
    poly (fun H => f H + g H) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun H => by simp only [hp,hq,map_add]⟩

private theorem ptotal {I : Type} [Fintype I] {f : I → D k m → ℝ} (hf : ∀ i, poly (f i)) :
    poly (fun H => ∑ i, f i H) := by
  unfold poly at hf
  choose p e using hf
  exact ⟨∑ i, p i,fun H => by simp only [e,map_sum]⟩

private def stable (P : D k m → Prop) : Prop :=
  ∃ p : MvPolynomial (Vars k m) ℚ, p ≠ 0 ∧
    ∀ H H', atArray H p ≠ 0 → atArray H' p ≠ 0 → (P H ↔ P H')

private theorem allStable {I : Type} [Fintype I] {P : I → D k m → Prop}
    (h : ∀ i, stable (P i)) : stable (fun H => ∀ i, P i H) := by
  unfold stable at h
  choose p h1 h2 using h
  refine ⟨∏ i,p i,Finset.prod_ne_zero_iff.mpr (fun i _ => h1 i),?_⟩
  intro H K e g
  rw [map_prod] at e g
  exact forall_congr' fun i => h2 i H K
    (Finset.prod_ne_zero_iff.mp e i (Finset.mem_univ i))
    (Finset.prod_ne_zero_iff.mp g i (Finset.mem_univ i))

private theorem zeroStable {f : D k m → ℝ} (h : poly f) :
    stable (fun H => f H = 0) := by
  obtain ⟨p,hp⟩ := h
  by_cases e : p = 0
  · exact ⟨1,one_ne_zero,fun _ _ _ _ => by simp [hp,e]⟩
  exact ⟨p,e,fun H K a b => by simp only [hp,iff_of_false a b]⟩

private abbrev PositionMap (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] Values
private def sec (g : D k m → PositionMap k) : Prop :=
  ∀ a l, poly (fun H => g H (Pi.single a 1) l)

private def cut (p : Fin m → Tag) (r : Fin m × Labels) (H : D k m) : PositionMap k →ₗ[ℝ] ℝ where
  toFun A := incidence (fun j => encoder (p j)) H A r.1 r.2
  map_add' := by intros; simp
  map_smul' := by intros; simp

private theorem readsec {g : D k m → PositionMap k} (s : sec g) (j : Fin m) (l : Labels) :
    poly (fun H => g H (H j) l) := by
  have e (H : D k m) : g H (H j) l = ∑ a, H j a * g H (Pi.single a 1) l := by
    have v : (∑ a, H j a • (Pi.single a 1 : Fin k → ℝ)) = H j := by
      funext b
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [← v]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [e]
  exact ptotal (f := fun i H => H j i * g H (Pi.single i 1) l) fun i =>
    pm (px j i) (s i l)

private theorem cutPoly (p : Fin m → Tag) (r : Fin m × Labels)
    {g : D k m → PositionMap k} (s : sec g) : poly (fun H => cut p r H (g H)) :=
  ps (readsec s r.1 r.2) (readsec s r.1 (p r.1 r.2))

private theorem vanSpan {U I : Type} [AddCommGroup U] [Module ℝ U] (l : U →ₗ[ℝ] ℝ)
    {g : I → U} (e : ∀ i, l (g i) = 0) {x} (h : x ∈ span ℝ (Set.range g)) :
    l x = 0 := by
  suffices span ℝ (Set.range g) ≤ ker l from mem_ker.mp (this h)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mem_ker.mpr (e i)

private theorem pivot {U I : Type} [AddCommGroup U] [Module ℝ U] (l : U →ₗ[ℝ] ℝ)
    (g : I → U) (a : I) (ok : l (g a) ≠ 0) (x : U) :
    (x ∈ span ℝ (Set.range g) ∧ l x = 0) ↔ x ∈ span ℝ
      (Set.range (fun i => l (g a) • g i - l (g i) • g a)) := by
  let f : U →ₗ[ℝ] U := l (g a) • LinearMap.id - l.smulRight (g a)
  change _ ↔ x ∈ span ℝ (Set.range (f ∘ g))
  rw [Set.range_comp, ← Submodule.map_span]
  have defn (y) : f y = l (g a) • y - l y • g a := rfl
  constructor
  · rintro ⟨h,e⟩
    refine ⟨(l (g a))⁻¹ • x,smul_mem _ _ h,?_⟩
    rw [map_smul,defn,e,zero_smul,sub_zero,inv_smul_smul₀ ok]
  · rintro ⟨y,h,rfl⟩
    rw [defn]
    exact ⟨sub_mem (smul_mem _ _ h) (smul_mem _ _ (subset_span (Set.mem_range_self a))),
      by simp [mul_comm]⟩

private abbrev Idx (k : ℕ) := Fin k × Labels
private def unitMap (i : Idx k) : PositionMap k :=
  (LinearMap.proj i.1 : (Fin k → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single i.2 1 : Values)

private theorem initSpan (A : PositionMap k) : A ∈ span ℝ (Set.range (unitMap (k := k))) := by
  let u (i : Idx k) := A (Pi.single i.1 1) i.2
  have e : ∑ i, u i • unitMap i = A := by
    apply LinearMap.ext
    intro v
    have ex : (∑ a, v a • (Pi.single a 1 : Fin k → ℝ)) = v := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply,mul_ite]
    conv_rhs => rw [← ex]
    funext l
    cases l <;>
    simp [Fintype.sum_prod_type,unitMap,LinearMap.sum_apply,Finset.sum_apply,
      Pi.single_apply,mul_ite,u,mul_comm]
  rw [← e]
  exact sum_mem (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i)))

private def solves (p : Fin m → Tag) (s : Finset (Fin m × Labels)) (H : D k m) (A : PositionMap k) :=
  ∀ r ∈ s, cut p r H A = 0

private theorem gens (p : Fin m → Tag) (s : Finset (Fin m × Labels)) :
    ∃ (q : MvPolynomial (Vars k m) ℚ) (g : Idx k → D k m → PositionMap k), q ≠ 0 ∧
      (∀ i, sec (g i)) ∧ ∀ H, atArray H q ≠ 0 →
        ∀ A, solves p s H A ↔ A ∈ span ℝ (Set.range (fun i => g i H)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,fun i _ => unitMap i,one_ne_zero,?_,?_⟩
    · intro i a l
      simp [unitMap,Pi.single_apply]
      split_ifs <;> first | simpa using pc (k:=k) (m:=m) 0 | simpa using pc (k:=k) (m:=m) 1
    intro H _ A
    exact ⟨fun _ => initSpan A, fun _ r hr => False.elim (Finset.notMem_empty r hr)⟩
  | @insert r s _ ih =>
    obtain ⟨q,g,qn,hg,e⟩ := ih
    have rule (H : D k m) (A) : solves p (insert r s) H A ↔
        solves p s H A ∧ cut p r H A = 0 := by
      simp [solves,and_comm]
    by_cases z : ∀ i H, cut p r H (g i H) = 0
    · refine ⟨q,g,qn,hg,?_⟩
      intro H h A
      rw [rule,e H h]
      exact ⟨And.left,fun t => ⟨t,vanSpan _ (fun i => z i H) t⟩⟩
    push Not at z
    obtain ⟨a,L,n⟩ := z
    obtain ⟨b,bh⟩ := cutPoly p r (hg a)
    have bn : b ≠ 0 := by
      intro h
      apply n
      simpa [h] using bh L
    refine ⟨q*b,fun i H => cut p r H (g a H) • g i H - cut p r H (g i H) • g a H,
      mul_ne_zero qn bn,?_,?_⟩
    · intro i t l
      exact ps (pm (cutPoly p r (hg a)) (hg i t l)) (pm (cutPoly p r (hg i)) (hg a t l))
    intro H h A
    rw [map_mul,ne_eq,mul_eq_zero,not_or] at h
    rw [rule,e H h.1]
    exact pivot _ _ a (by simpa only [bh] using h.2) A

private def oneSide (w : Fin 5 → ℝ) (s : Fin 5 → Labels) (a b : Fin k) :
    PositionMap k →ₗ[ℝ] PositionMap k →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B => ∑ i, w i * (sites A s i a * sites B s i b)
      map_add' := by intro x y; simp [sites,mul_add,Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [sites,Finset.mul_sum,mul_left_comm c] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro B
    simp [sites,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro B
    simp [sites,Finset.mul_sum,mul_assoc,mul_left_comm c]

private def gap (w : Masses 5) (a b : Fin k) :=
  oneSide w.1 Sum.inl a b - oneSide w.2 Sum.inr a b

private theorem sidePoly {w : Fin 5 → ℝ} (hw : ∀ i, ∃ a : ℚ, w i = ↑a)
    {g f : D k m → PositionMap k} (hg : sec g) (hf : sec f) (s : Fin 5 → Labels) (a b : Fin k) :
    poly (fun H => oneSide w s a b (g H) (f H)) := by
  apply ptotal (f := fun i H => w i * (sites (g H) s i a * sites (f H) s i b))
  intro i
  obtain ⟨q,e⟩ := hw i
  simp only [e]
  exact pm (pc q) (pm (hg a (s i)) (hf b (s i)))

private theorem gapPoly {w : Masses 5} (hw : w ∈ rational 5)
    {g f : D k m → PositionMap k} (hg : sec g) (hf : sec f) (a b : Fin k) :
    poly (fun H => gap w a b (g H) (f H)) :=
  ps (sidePoly hw.1 hg hf _ a b) (sidePoly hw.2 hg hf _ a b)

private theorem polar {U I : Type} [AddCommGroup U] [Module ℝ U]
    (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (g : I → U) :
    (∀ x ∈ span ℝ (Set.range g), B x x = 0) ↔
      ∀ i j, B (g i) (g j) + B (g j) (g i) = 0 := by
  have gen (i) : g i ∈ span ℝ (Set.range g) := subset_span (Set.mem_range_self _)
  constructor
  · intro h i j
    have e := h _ (add_mem (gen i) (gen j))
    simpa only [map_add,add_apply,h _ (gen i),h _ (gen j),zero_add,add_zero,add_comm]
      using e
  · intro h x hx
    let S := B + B.flip
    have t (i) : S (g i) x = 0 :=
      vanSpan (S (g i)) (h i) hx
    have e : B x x + B x x = 0 := vanSpan (S.flip x) t hx
    rw [← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero

private theorem entryStable {w : Masses 5} (hw : w ∈ rational 5)
    (p : Fin m → Tag) (a b : Fin k) :
    stable (fun H : D k m =>
      ∀ A ∈ ker (incidence (fun j => encoder (p j)) H), gap w a b A A = 0) := by
  obtain ⟨q,g,qn,hg,e⟩ := gens (k := k) p Finset.univ
  let P (i j : Idx k) (H : D k m) :=
    gap w a b (g i H) (g j H) + gap w a b (g j H) (g i H) = 0
  have ss : stable (fun H => ∀ i j, P i j H) :=
    allStable (P := fun i H => ∀ j, P i j H) fun i => allStable (P := P i)
      fun j => zeroStable (pa (gapPoly hw (hg i) (hg j) a b) (gapPoly hw (hg j) (hg i) a b))
  obtain ⟨b',bn,r⟩ := ss
  refine ⟨q*b',mul_ne_zero qn bn,?_⟩
  have key (H : D k m) (h : atArray H q ≠ 0) :
      (∀ A ∈ ker (incidence (fun j => encoder (p j)) H), gap w a b A A = 0) ↔
        ∀ i j, P i j H := by
    have k0 (A : PositionMap k) : A ∈ ker (incidence (fun j => encoder (p j)) H) ↔
        solves p Finset.univ H A := by
      rw [mem_ker]
      exact ⟨fun f r _ => congrFun (congrFun f r.1) r.2,
        fun t => funext fun j => funext fun l => t (j,l) (Finset.mem_univ _)⟩
    simp_rw [k0,e H h]
    exact polar (gap w a b) (fun i => g i H)
  intro H K h t
  rw [map_mul,ne_eq,mul_eq_zero,not_or] at h t
  exact (key H h.1).trans ((r H K h.2 t.2).trans (key K t.1).symm)

private theorem recoverStable (k m : ℕ) : stable (fun H : D k m => recovers H) := by
  obtain ⟨T,hT,e⟩ := strictFiveClaim
  let Q (w : ↥T) := {p : Fin m → Tag // ∀ j, budget w.val (p j)}
  let P (w : ↥T) (p : Q w) (a b : Fin k) (H : D k m) :=
    ∀ A ∈ ker (incidence (fun j => encoder (p.val j)) H), gap w.val a b A A = 0
  have ss : stable (fun H => ∀ w p a b, P w p a b H) := by
    apply allStable (P := fun w H => ∀ p a b, P w p a b H)
    intro w
    apply allStable (P := fun p H => ∀ a b, P w p a b H)
    intro p
    apply allStable (P := fun a H => ∀ b, P w p a b H)
    intro a
    exact allStable (P := P w p a) fun b =>
      entryStable (hT w.property).2 p.val a b
  have eq (H : D k m) : recovers H ↔ ∀ w p a b, P w p a b H := by
    unfold recovers
    rw [e k m H]
    constructor
    · intro h w p a b A hA
      exact sub_eq_zero.mpr (h w.val w.property p.val p.property A hA a b)
    intro h w hw p hp A hA a b
    exact sub_eq_zero.mp (h ⟨w,hw⟩ ⟨p,hp⟩ a b A hA)
  obtain ⟨p,pn,t⟩ := ss
  exact ⟨p,pn,fun H K h l => (eq H).trans ((t H K h l).trans (eq K).symm)⟩

private theorem ratPoint (p : MvPolynomial (Vars k m) ℚ) (h : p ≠ 0) :
    inhabitedByRat p := by
  by_contra no
  apply h
  apply MvPolynomial.funext
  intro x
  have z : atArray (fun j a => ((x (j,a) : ℚ) : ℝ)) p = 0 := by
    by_contra n
    exact no ⟨fun j a => x (j,a),n⟩
  have t : (Rat.castHom ℝ) (MvPolynomial.eval x p) = 0 :=
    (MvPolynomial.eval₂_comp (Rat.castHom ℝ) x p).trans z
  rw [map_zero]
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact t)

theorem genericClaim : GenericClaim := by
  intro k m
  obtain ⟨p,h,r⟩ := recoverStable k m
  exact ⟨p,h,ratPoint p h,r⟩

theorem transferClaim : TransferClaim := by
  rintro k _ ⟨H,alg,ok⟩
  obtain ⟨p,h,r,t⟩ := genericClaim k (2*k)
  have a : atArray H p ≠ 0 := fun e => h (alg (e.trans (map_zero _).symm))
  exact ⟨p,h,r,fun K e => (t H K a e).mp ok⟩
end F20
