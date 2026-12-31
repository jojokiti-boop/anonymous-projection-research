import Eval02
import Space
import Mobility
import Assembly
noncomputable section
set_option maxHeartbeats 1100000
namespace F6.Space
open Module Polynomial Finset
variable {K ι : Type} [Field K] {m k : ℕ}
variable {x z : ℝ} {y : ι → ℝ} {s : Fin m → K} {B : Fin m → ι → ι → Prop}

theorem deg_iff (hx : 0 < x) (hx1 : x < 1) (hy : ∀ i, 0 < y i)
    (p : ι → K[X]) :
    (∀ v j, (p v).coeff j ≠ 0 → z ≤ x^j * y v) ↔
    ∀ v, p v ≠ 0 → z ≤ x^(p v).natDegree * y v := by
  refine ⟨fun h v hv => h v _ (leadingCoeff_ne_zero.mpr hv), ?_⟩
  intro h v j hj
  have hn : p v ≠ 0 := by intro e; simp [e] at hj
  exact (h v hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hx.le hx1.le (le_natDegree_of_ne_zero hj)) (hy v).le)

theorem factor_cut {u : ℝ} {j : ℕ} (hx : 0 < x) (hx1 : x < 1) (hu : 0 < u)
    {p q : K[X]} (h : p ≠ 0 → z/x^j ≤ x^p.natDegree * u) (hd : q.natDegree ≤ j)
    (hn : q*p ≠ 0) : z ≤ x^(q*p).natDegree * u := by
  obtain ⟨hq,hp⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul hq hp, pow_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hx.le hx1.le hd) (by positivity))
  exact (div_le_iff₀' (pow_pos hx j)).mp (h hp)

variable (i : Fin m) (q : ι → K[X])
variable (hx : 0 < x) (hx1 : x < 1) (hy : ∀ i, 0 < y i)
    (hd : ∀ v, (q v).natDegree ≤ k-1) (hk : 2 ≤ k)
    (hm : ∀ j, j ≠ i → ∀ v w, B j v w → (q v).eval (s j) = (q w).eval (s j))

include hx hx1 hy hd hk hm in
theorem shift_mem (p : F y x (z/x) s B) (r : F y x (z/x^k) s B) :
    (fun v => (X - C (s i)) * (p.val v + q v * r.val v)) ∈ F y x z s B := by
  constructor
  · have hp := (deg_iff hx hx1 hy _).mp p.property.1
    have hr := (deg_iff hx hx1 hy _).mp r.property.1
    have ha : ∀ v j, ((X-C (s i))*p.val v).coeff j ≠ 0 → z ≤ x^j * y v := by
      apply (deg_iff hx hx1 hy (fun v => (X-C (s i))*p.val v)).mpr
      intro v
      apply factor_cut (j:=1) hx hx1 (hy v) _ (by simp)
      simpa using hp v
    have hb : ∀ v j, (((X-C (s i))*q v)*r.val v).coeff j ≠ 0 → z ≤ x^j * y v := by
      apply (deg_iff hx hx1 hy (fun v => ((X-C (s i))*q v)*r.val v)).mpr
      intro v
      apply factor_cut hx hx1 (hy v) (hr v)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      have := hd v
      omega
    intro v j hn
    dsimp only at hn
    rw [mul_add,← mul_assoc,coeff_add] at hn
    by_cases h : ((X-C (s i))*p.val v).coeff j = 0
    · apply hb v j
      simpa [h] using hn
    exact ha v j h
  · intro j v w hh
    by_cases hij : j = i
    · subst j; simp
    simp [p.property.2 j v w hh, r.property.2 j v w hh, hm j hij v w hh]

def mix (z : ℝ) (s : Fin m → K) (hx : 0 < x) (hx1 : x < 1) (hy : ∀ i, 0 < y i)
    (hd : ∀ v, (q v).natDegree ≤ k-1) (hk : 2 ≤ k)
    (hm : ∀ j, j ≠ i → ∀ v w, B j v w → (q v).eval (s j) = (q w).eval (s j)) :
    (F y x (z/x) s B × F y x (z/x^k) s B) →ₗ[K] F y x z s B where
  toFun p := ⟨_,shift_mem i q hx hx1 hy hd hk hm p.1 p.2⟩
  map_add' a b := by
    apply Subtype.ext
    funext v
    change (X-C (s i)) * ((a.1.val v + b.1.val v) + q v * (a.2.val v + b.2.val v)) = (X-C (s i)) * (a.1.val v + q v * a.2.val v) + (X-C (s i)) * (b.1.val v + q v * b.2.val v)
    ring
  map_smul' c a := by
    apply Subtype.ext
    funext v
    change (X-C (s i)) * (c • a.1.val v + q v * (c • a.2.val v)) = c • ((X-C (s i)) * (a.1.val v + q v * a.2.val v))
    simp only [smul_eq_C_mul]; ring

theorem pair_count {U V W E G : Type}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup E] [Module K E] [AddCommGroup G] [Module K G]
    {J : Type} [Fintype J] (e : W →ₗ[K] E) (r : V →ₗ[K] G)
    (R : (U × V) →ₗ[K] ((LinearMap.ker e) × (J → K)))
    (h : finrank K (LinearMap.ker R) ≤ finrank K (LinearMap.ker r)) :
    finrank K (LinearMap.range e) + finrank K (LinearMap.range r) + finrank K U ≤
      finrank K W + Fintype.card J := by
  have h1 := R.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range R).finrank_le
  rw [Module.finrank_prod] at h1 h2
  rw [Module.finrank_pi] at h2
  have h3 := e.finrank_range_add_finrank_ker
  have h4 := r.finrank_range_add_finrank_ker
  omega

include hx hx1 hy hd hk hm in
theorem rank_pair (S T : Finset ι) (A : ι → Prop) [DecidablePred A]
    (hq : Mobile (B i) A (fun v => (q v).eval (s i)))
    [Module.Finite K (F y x z s B)] [Module.Finite K (F y x (z/x) s B)]
    [Module.Finite K (F y x (z/x^k) s B)] :
    finrank K (LinearMap.range (ev y x z s B i S)) +
    finrank K (LinearMap.range (ev y x (z/x^k) s B i T)) +
    finrank K (F y x (z/x) s B) ≤
    finrank K (F y x z s B) + (T.filter (fun v => ¬ A v)).card := by
  let U := F y x (z/x) s B
  let V := F y x (z/x^k) s B
  let e := ev y x z s B i S
  let r := ev y x (z/x^k) s B i T
  let W := T.filter (fun v => ¬ A v)
  let snd := LinearMap.snd K U V
  let M := mix i q z s hx hx1 hy hd hk hm
  have hM (p : U × V) : M p ∈ LinearMap.ker e := by
    rw [LinearMap.mem_ker]
    funext v
    change eval (s i) ((X-C (s i)) * (p.1.val v + q v * p.2.val v)) = 0
    simp
  let R : (U × V) →ₗ[K] ((LinearMap.ker e) × (W → K)) := (M.codRestrict (LinearMap.ker e) hM).prod ((ev y x (z/x^k) s B i W).comp snd)
  have zero (p : U × V) (hp : p ∈ LinearMap.ker R) (v : ι) :
      p.1.val v + q v * p.2.val v = 0 := by
    have he := congrArg (fun u => u.1.val.val v) (LinearMap.mem_ker.mp hp)
    change (X-C (s i)) * (p.1.val v + q v * p.2.val v) = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (X_sub_C_ne_zero _)
  have mem (p : LinearMap.ker R) : snd p.val ∈ LinearMap.ker r := by
    rw [LinearMap.mem_ker]
    funext v
    change (p.val.2.val v).eval (s i) = 0
    by_cases hv : A v
    · refine product_vanishes (e:=fun u => (p.val.2.val u).eval (s i)) hq
        (p.val.2.property.2 i) ?_ _ hv
      intro u w h
      have aux (a : ι) := congrArg (eval (s i)) (zero p.val p.property a)
      simp only [eval_add,eval_mul,eval_zero] at aux
      apply add_left_cancel (a := (p.val.1.val u).eval (s i))
      rw [aux u, p.val.1.property.2 i u w h, aux w]
    · let a : W := ⟨v,mem_filter.mpr ⟨v.property,hv⟩⟩
      exact congrArg (fun u => u.2 a) (LinearMap.mem_ker.mp p.property)
  let C' := (snd.domRestrict (LinearMap.ker R)).codRestrict (LinearMap.ker r) mem
  have hC : Function.Injective C' := by
    intro p p' h
    have hd' : p.val.2 = p'.val.2 := congrArg Subtype.val h
    apply Subtype.ext
    refine Prod.ext ?_ hd'
    apply Subtype.ext
    funext v
    apply add_right_cancel (b := q v * p.val.2.val v)
    rw [zero p.val p.property,hd',zero p'.val p'.property]
  have hc := LinearMap.finrank_le_finrank_of_injective hC
  have bound := pair_count (U:=↥U) (J:=↥W) e r R hc
  rw [Fintype.card_coe] at bound
  exact bound
end F6.Space
