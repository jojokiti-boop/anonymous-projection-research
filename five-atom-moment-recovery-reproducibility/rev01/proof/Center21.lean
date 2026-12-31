import Center21Target
import Mathlib.Tactic.Ring
noncomputable section
open F18 F19 F20 LinearMap
namespace F21
open scoped Classical
private abbrev Five := Fin 5 → ℝ
private def total (w : Five) := ∑ i, w i
private def wt (w : Five) : Five →ₗ[ℝ] ℝ where
  toFun x := ∑ i, w i * x i
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.mul_sum,mul_left_comm c]

private def disp : Five →ₗ[ℝ] Four where
  toFun z i := z i.succ - z 0
  map_add' := by intros; funext i; simp; abel
  map_smul' := by intros; funext i; simp [mul_sub]

private def fill : Four →ₗ[ℝ] Five where
  toFun x := Fin.cons 0 x
  map_add' := by
    intros; funext i; cases i using Fin.cases <;> simp
  map_smul' := by
    intros; funext i; cases i using Fin.cases <;> simp

private def lift5 (w : Five) : Four →ₗ[ℝ] Five where
  toFun x i := total w * fill x i - wt w (fill x)
  map_add' := by intros; funext i; simp [mul_add]; abel
  map_smul' := by intros; funext i; simp; ring

private lemma liftDisp (w z : Five) (i : Fin 5) :
    lift5 w (disp z) i = total w * z i - wt w z := by
  have e (j) : fill (disp z) j = z j - z 0 := by
    cases j using Fin.cases <;> simp [fill,disp]
  have f : wt w (fill (disp z)) = wt w z - total w * z 0 := by
    simp [wt,total,e,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  change total w * fill (disp z) i - wt w (fill (disp z)) = _
  rw [e,f]
  ring

private def metric (w : Five) : Form where
  toFun x :=
    { toFun y := ∑ i, w i * (lift5 w x i * lift5 w y i)
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro c y; simp [Finset.mul_sum,mul_left_comm c] }
  map_add' := by
    intros; apply LinearMap.ext; intro z
    simp [add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c y; apply LinearMap.ext; intro z
    simp [mul_assoc,Finset.mul_sum,mul_left_comm c]

private lemma rsum {f : Five} (h : ∀ i, rat (f i)) : rat (∑ i, f i) := by
  unfold rat at h
  choose q e using h
  exact ⟨∑ i, q i,by simp [e]⟩

private lemma rmul {x y} (h : rat x) (g : rat y) : rat (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,by simp⟩

private lemma rsub {x y} (h : rat x) (g : rat y) : rat (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,by simp⟩

private lemma rLift {w : Five} (h : ∀ i, rat (w i)) {x : Four} (a : rvec x) (i : Fin 5) :
    rat (lift5 w x i) := by
  have f (j) : rat (fill x j) := by
    cases j using Fin.cases with
    | zero => exact ⟨0,by simp [fill]⟩
    | succ t => simpa [fill] using a t
  exact rsub (rmul (rsum h) (f i))
    (rsum (f:=fun j => w j * fill x j) (fun j => rmul (h j) (f j)))

private lemma totalpos {w : Five} (h : ∀ i, 0 < w i) : 0 < total w :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

private lemma metricPos {w : Five} (hw : ∀ i, 0 < w i) (hr : ∀ i, rat (w i)) :
    positiveForm (metric w) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp [metric,mul_comm]
  · intro x nx
    have u : ∃ i, lift5 w x i ≠ 0 := by
      by_contra t
      push Not at t
      apply nx
      funext i
      have g : total w * x i = 0 := by
        have eq := (t i.succ).trans (t 0).symm
        simpa [lift5,fill] using eq
      exact (mul_eq_zero.mp g).resolve_left (totalpos hw).ne'
    obtain ⟨j,hj⟩ := u
    change 0 < ∑ i, w i * (lift5 w x i * lift5 w x i)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (mul_self_nonneg _))
      ⟨j,Finset.mem_univ j,mul_pos (hw j) (mul_self_pos.mpr hj)⟩
  · intro x y hx hy
    exact rsum (f:=fun i => w i * (lift5 w x i * lift5 w y i))
      (fun i => rmul (hr i) (rmul (rLift hr hx i) (rLift hr hy i)))

private lemma byLabel (s : Fin 5 → Labels) (p : Tag) (w : Five) (f : Labels → ℝ)
    (h : ∀ l, f l = f (p l)) :
    (∑ i, w i * f (s i)) = ∑ l, (∑ i, if p (s i) = l then w i else 0) * f l := by
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Labels))]
  apply Finset.sum_congr rfl
  intro i _
  simpa using congrArg (w i * ·) (h (s i))

private lemma common {w : Masses 5} {p : Tag} (h : budget w p) (f : Labels → ℝ)
    (e : ∀ l, f l = f (p l)) :
    (∑ i, w.1 i * f (.inl i)) = ∑ i, w.2 i * f (.inr i) := by
  rw [byLabel Sum.inl p w.1 f e,byLabel Sum.inr p w.2 f e]
  exact Finset.sum_congr rfl (fun l _ => congrArg (· * f l) (h l))

private def pack (w : Masses 5) : Eight →ₗ[ℝ] Values where
  toFun z := Sum.elim (lift5 w.1 z.1) (lift5 w.2 z.2)
  map_add' := by intros; funext l; cases l <;> simp
  map_smul' := by intros; funext l; cases l <;> simp
private def slot (w : Masses 5) (p : Tag) : Cut := (encoder p).comp (pack w)
private lemma slotOKof {w : Masses 5} (r : w ∈ rational 5)
    {p : Tag} (h : budget w p) : slotOK (metric w.1) (metric w.2) (slot w p) := by
  constructor
  · intro z t u l
    have m (i) : rat (pack w z i) := by
      cases i with
      | inl i => exact rLift r.1 t i
      | inr i => exact rLift r.2 u i
    exact rsub (m l) (m (p l))
  intro x y e g
  have f (i) : pack w x i * pack w y i = pack w x (p i) * pack w y (p i) :=
    congrArg₂ (· * ·) (sub_eq_zero.mp (congrFun e i)) (sub_eq_zero.mp (congrFun g i))
  exact common h (fun i => pack w x i * pack w y i) f

private def part (s : Fin 5 → Labels) : Values →ₗ[ℝ] Five where
  toFun z i := z (s i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
private def delta : Values →ₗ[ℝ] Eight :=
  (disp.comp (part Sum.inl)).prod (disp.comp (part Sum.inr))

private lemma toSlot {w : Masses 5} {p : Tag} (h : budget w p)
    (z : Values) (e : encoder p z = 0) : slot w p (delta z) = 0 := by
  have ez (l) : z l = z (p l) := sub_eq_zero.mp (congrFun e l)
  have t : total w.1 = total w.2 := by
    simpa [total] using common h (fun _ => 1) (fun _ => rfl)
  have a : wt w.1 (part Sum.inl z) = wt w.2 (part Sum.inr z) := common h z ez
  have calcZ (l) : pack w (delta z) l = total w.1 * z l - wt w.1 (part Sum.inl z) := by
    cases l with
    | inl i => exact liftDisp w.1 (part Sum.inl z) i
    | inr i =>
      rw [a,t]
      exact liftDisp w.2 (part Sum.inr z) i
  funext i
  exact sub_eq_zero.mpr ((calcZ i).trans ((congrArg (fun u => total w.1 * u -
    wt w.1 (part Sum.inl z)) (ez i)).trans (calcZ (p i)).symm))

private lemma expand5 (w x y : Five) :
    metric w (disp x) (disp y) =
      total w * total w * (∑ i, w i * (x i * y i)) - total w * wt w x * wt w y := by
  let M := total w
  let a := wt w x
  let b := wt w y
  calc
    _ = ∑ i, (M*M * (w i * (x i*y i)) - M*b * (w i*x i) -
               M*a * (w i*y i) + (a*b) * w i) := by
       change (∑ i, w i * (lift5 w (disp x) i * lift5 w (disp y) i)) = _
       apply Finset.sum_congr rfl
       intro i _
       rw [liftDisp,liftDisp]
       unfold M a b
       ring
    _ = _ := by
       rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
         ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
       change M*M * _ - M*b*a - M*a*b + a*b*M = M*M * _ - M*a*b
       ring

private lemma noMissing {b d : Form} (hb : positiveForm b)
    {k : ℕ} {C : Fin (2*k) → Cut} {H : Fin (2*k) → Fin k → ℝ}
    (g : nullImage H b d C) (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (e : ∀ i, f (H i) = 0) (u : Fin k → ℝ) : f u = 0 := by
  let x : Four := fun _ => 1
  let B := f.smulRight ((x,0) : Eight)
  have z : (f u) • x = 0 := by
    by_contra a
    have t := g B (by intro i; simp [B,e]) u u
    have w : b (f u • x) (f u • x) = 0 := by simpa [B] using t
    exact (hb.2.1 _ a).ne' w
  simpa [x] using congrFun z 0

private lemma fromLinear {k : ℕ} (hk : 4 ≤ k) {H : Fin (2*k) → Fin k → ℝ}
    {w : Masses 5} (pos : w ∈ admissible true 5) (r : w ∈ rational 5)
    {p : Fin (2*k) → Tag} (hp : ∀ i, budget w (p i))
    (g : nullImage H (metric w.1) (metric w.2) (fun i => slot w (p i)))
    (A : (Fin k → ℝ) →ₗ[ℝ] Values)
    (hA : A ∈ ker (incidence (fun i => encoder (p i)) H)) :
    moments w (sites A Sum.inl) (sites A Sum.inr) := by
  change (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2 i) at pos
  have e (i) : encoder (p i) (A (H i)) = 0 := congrFun (mem_ker.mp hA) i
  have m : total w.1 = total w.2 := by
    simpa [total] using common (hp ⟨0,by omega⟩) (fun _ => 1) (fun _ => rfl)
  have eq (u) : wt w.1 (part Sum.inl (A u)) = wt w.2 (part Sum.inr (A u)) := by
    let f := (wt w.1).comp ((part Sum.inl).comp A) - (wt w.2).comp ((part Sum.inr).comp A)
    apply sub_eq_zero.mp
    apply noMissing (metricPos pos.1 r.1) g f _ u
    intro i
    exact sub_eq_zero.mpr (common (hp i) (A (H i))
      (fun l => sub_eq_zero.mp (congrFun (e i) l)))
  intro a b
  let x := A (Pi.single a 1)
  let y := A (Pi.single b 1)
  have t := g (delta.comp A) (fun i => toSlot (hp i) (A (H i)) (e i))
    (Pi.single a 1) (Pi.single b 1)
  change metric w.1 (disp (part Sum.inl x)) (disp (part Sum.inl y)) =
    metric w.2 (disp (part Sum.inr x)) (disp (part Sum.inr y)) at t
  unfold x y at t
  rw [expand5,expand5,m,eq,eq] at t
  exact mul_left_cancel₀ (mul_ne_zero (totalpos pos.2).ne' (totalpos pos.2).ne')
    (sub_left_inj.mp t)

theorem centerClaim : CenterClaim := by
  intro k hk H g
  obtain ⟨T,hT,t⟩ := strictFiveClaim
  apply (t k (2*k) H).mpr
  intro w hw p hp
  have h := hT hw
  have a : (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2 i) := h.1
  exact fromLinear hk h.1 h.2 hp
    (g _ _ _ (metricPos a.1 h.2.1) (metricPos a.2 h.2.2) (fun i => slotOKof h.2 (hp i)))

theorem independentClaim : IndependentClaim := by
  rintro k hk ⟨H,i,g⟩
  exact transferClaim k hk ⟨H,i,centerClaim k hk H g⟩

private lemma point21 {k m : ℕ} (p : MvPolynomial (Vars k m) ℚ) (h : p ≠ 0) :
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

theorem thresholdBridgeClaim : ThresholdBridgeClaim := by
  intro k hk
  refine ⟨?_,fun m hm => lowerClaim k m hk hm⟩
  intro geom
  obtain ⟨T,hT,t⟩ := strictFiveClaim
  let I := {s : ↥T × (Fin (2*k) → Tag) // ∀ i, budget s.1.val (s.2 i)}
  have inst : Fintype I := by unfold I; infer_instance
  have piv (s : I) :
      ∃ P : MvPolynomial (Vars k (2*k)) ℚ, P ≠ 0 ∧
        ∀ H : Fin (2*k) → Fin k → ℝ, atArray H P ≠ 0 →
          nullImage H (metric s.val.1.val.1) (metric s.val.1.val.2)
            (fun i => slot s.val.1.val (s.val.2 i)) := by
    have h := hT s.val.1.property
    have a : (∀ i, 0 < s.val.1.val.1 i) ∧ (∀ i, 0 < s.val.1.val.2 i) := h.1
    exact geom _ _ _ (metricPos a.1 h.2.1) (metricPos a.2 h.2.2)
      (fun i => slotOKof h.2 (s.property i))
  choose P nonzero good using piv
  let Q := ∏ i, P i
  have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i)
  refine ⟨Q,qn,point21 Q qn,?_⟩
  intro H h
  apply (t k (2*k) H).mpr
  intro w hw p hp
  let s : I := ⟨(⟨w,hw⟩,p),hp⟩
  unfold Q at h
  rw [map_prod] at h
  exact fromLinear hk (hT hw).1 (hT hw).2 hp (good s H
    (Finset.prod_ne_zero_iff.mp h s (Finset.mem_univ _)))
end F21
