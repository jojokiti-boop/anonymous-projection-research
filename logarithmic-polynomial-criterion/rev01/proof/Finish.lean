import Budget
import Dyadic

noncomputable section
namespace F6.Geo
open Finset Polynomial F6.Lift
set_option maxHeartbeats 1000000
variable {m k n N : ℕ} {a : ℝ}

def rootBase (k : ℕ) (a : ℝ) := ((1+a^k)/2)^((1:ℝ)/(k:ℝ))

theorem base_power (_hk : 2 ≤ k) (ha : 0 < a) (l : ℕ) :
    (rootBase k a)^l = ((1+a^k)/2)^((l:ℝ)/(k:ℝ)) := by
  unfold rootBase
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem base_bounds (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1) :
    a ≤ rootBase k a ∧ rootBase k a ≤ 1 := by
  have h0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h : rootBase k a ^ k = (1+a^k)/2 := by
    rw [base_power hk ha,div_self h0.ne',Real.rpow_one]
  have h1 := pow_le_one₀ ha.le ha1.le (n:=k)
  have hq : 0 ≤ rootBase k a := by unfold rootBase; positivity
  constructor
  · by_contra! hh
    have := pow_lt_pow_left₀ hh hq (show k ≠ 0 by omega)
    linarith
  · by_contra! hh
    have := pow_lt_pow_left₀ hh zero_le_one (show k ≠ 0 by omega)
    rw [one_pow] at this
    linarith

theorem moment {K : Type} [Field K] [Algebra ℝ K] {s : Fin m → K}
    (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (U : Finset K[X]) (hu : 1 < U.card) (hd : ∀ p ∈ U, p.natDegree ≤ k-1) :
    Profile m k (fun p : ↥U => (active (mom s) U p.val).card) ∧
      ∀ a : ℝ, 0 < a → a < 1 → g (a^(k-1)) U.card < mass (rootBase k a) (mom s) U := by
  classical
  let B := fun (i : Fin m) (v w : ↥U) => v.val.eval (s i) = w.val.eval (s i)
  let I := fun v : ↥U => active (mom s) U v.val
  have cover (i : Fin m) (v w : ↥U) (h : B i v w) (hne : v ≠ w) : i ∈ I v ∧ i ∈ I w := by
    have hn : v.val ≠ w.val := fun he => hne (Subtype.ext he)
    exact ⟨(active_iff _ _ _ _).mpr ⟨w.val,w.property,hn.symm,h⟩,
      (active_iff _ _ _ _).mpr ⟨v.val,v.property,hn,Eq.symm h⟩⟩

  have mate (i : Fin m) (v : ↥U) (h : i ∈ I v) : ∃ x y, B i v x ∧ B i v y ∧ x ≠ y := by
    obtain ⟨p,hp,hn,he⟩ := (active_iff _ _ _ _).mp h
    exact ⟨⟨p,hp⟩,v,he,rfl,fun e => hn (congrArg Subtype.val e)⟩
  have hN : 2 ≤ Fintype.card ↥U := by rw [Fintype.card_coe]; exact hu
  have hd' (v : ↥U) := hd v.val v.property
  have hB (i : Fin m) (v w : ↥U) (h : B i v w) : v.val.eval (s i) = w.val.eval (s i) := h
  have bu := actual_budget hal B I mate Subtype.val hd' hB Subtype.val_injective hk
  refine ⟨Scan.profile_from_budget s B I cover Subtype.val hd' hB Subtype.val_injective hk hN bu,?_⟩
  intro a ha ha1
  have hh := Scan.strict_from_budget s B I cover Subtype.val hd' hB Subtype.val_injective hk hN ha ha1 bu
  rw [mass,← sum_coe_sort,g]
  simp_rw [base_power hk ha]
  rw [Fin.sum_univ_eq_sum_range (fun j => (a^(k-1))^j)] at hh
  rw [Fintype.card_coe] at hh
  exact hh

theorem strict_generic (m N : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1) :
    Generic m k N (rootBase k a) (a^(k-1)) := by
  obtain ⟨h,h1⟩ := base_bounds hk ha ha1
  exact generic_strict (FractionRing (Par m k)) hk (ha.le.trans h) h1 (by positivity)
    (pow_le_pow_left₀ ha.le h _) (fun _ hs U hu _ hd => (moment hs hk U hu hd).2 a ha ha1)

theorem dyadic_generic (m N : ℕ) (hk : 2 ≤ k) : Generic m k N (base k) 0 :=
  generic_profile (FractionRing (Par m k)) hk (fun _ hs U hu _ hd => (moment hs hk U hu hd).1)

theorem separate_strict (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1)
    (h : ((2*n:ℕ):ℝ)*(rootBase k a)^m ≤ g (a^(k-1)) (2*n)) : Separates m k n :=
  variable_separates (by positivity) (pow_le_one₀ ha.le ha1.le) (strict_generic m (2*n) hk ha ha1) h

theorem separate_dyadic (hk : 2 ≤ k) (h : (2*n)^k ≤ 2^m) : Separates m k n :=
  generic_separates hk (dyadic_generic m (2*n) hk) h

end F6.Geo

noncomputable section
namespace F6.Geo
open Finset Polynomial
open scoped Classical
open F6.Lift
variable {k m N : ℕ}

def Uniform (m k N : ℕ) : Prop :=
  ∃ d : Par m k, d ≠ 0 ∧
    (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
      ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
    (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
      ∀ S : Finset (Fin k → ℝ), 1 < S.card → S.card ≤ N →
      ∀ a : ℝ, 0 < a → a < 1 →
      g (a^(k-1)) S.card < mass (rootBase k a) (proj (realRows x)) S)

section Aux
variable (K : Type) [Field K] [Algebra (Par m k) K] [IsFractionRing (Par m k) K]

theorem uniform_aux (hk : 2 ≤ k) [Algebra ℝ K] [IsScalarTower ℝ (Par m k) K] :
    Uniform m k N := by
  let f (i : Fin m) : Coord m k := (i,⟨0,by omega⟩)
  let x : Coord m k → K := coordinates K
  let s := x ∘ f
  have hi : AlgebraicIndependent ℝ x := independent K
  have hs : AlgebraicIndependent ℝ s := hi.comp f (fun _ _ he => congrArg Prod.fst he)
  let a (p : Coord m k) := (s p.1)^p.2.val
  let z (i : Fin m) (j : Fin k) := x (i,j) - a (i,j)
  obtain ⟨ρ,hρ⟩ := homotopy_embedding (K:=K) (L:=FractionRing K[X]) x a hi
  have he : Carries ρ (genericRow (m:=m) (k:=k) K) s z := fun i j => hρ (i,j)
  have sym (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (S : Finset (Fin k → K))
      (hS : 1 < S.card) (hN : S.card ≤ N) :
      g (t^(k-1)) S.card < mass (rootBase k t) (proj (genericRow (m:=m) K)) S := by
    obtain ⟨hle,hq1⟩ := base_bounds hk ht ht1
    exact source_strict he (ht.le.trans hle) hq1 (by positivity) (pow_le_pow_left₀ ht.le hle _)
      hs.injective (fun U hu _ hd => (moment hs hk U hu hd).2 t ht ht1) S hN hS
  let u (i : Fin m) (j : Fin k) : Par m k := MvPolynomial.X (i,j)
  choose d hne _ hsp using (fun l : ℕ => generic_projections K (Fin l) u)
  let D := ∏ l ∈ range (N+1), d l
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun l _ => hne l)
  refine ⟨D,hD,?_,?_⟩
  · intro A hA
    by_contra! h
    exact hD (MvPolynomial.funext_set A hA (fun x hx => by rw [h x hx,map_zero]))
  · intro x hx S hS hN t ht ht1
    have hdx : MvPolynomial.eval x (d S.card) ≠ 0 := by
      unfold D at hx
      rw [map_prod] at hx
      exact prod_ne_zero_iff.mp hx _ (mem_range.mpr (by omega))
    let e : ↥S ≃ Fin S.card := S.equivFin
    let y (v : Fin S.card) := (e.symm v).val
    have hy : Function.Injective y := Subtype.val_injective.comp e.symm.injective
    obtain ⟨Y,hY,hmatch⟩ := hsp S.card x hdx y hy
    let f (a : Fin k → ℝ) : Fin k → K := if ha : a ∈ S then Y (e ⟨a,ha⟩) else 0
    have hf : Set.InjOn f ↑S := by
      intro a ha b hb he
      change a ∈ S at ha
      change b ∈ S at hb
      unfold f at he
      rw [dif_pos ha, dif_pos hb] at he
      exact congrArg Subtype.val (e.injective (hY he))
    have he (i : Fin m) (a : Fin k → ℝ) (ha : a ∈ S) (b : Fin k → ℝ) (hb : b ∈ S)
        (heq : proj (realRows x) i a = proj (realRows x) i b) :
        proj (genericRow (m:=m) K) i (f a) = proj (genericRow (m:=m) K) i (f b) := by
      unfold f
      rw [dif_pos ha, dif_pos hb]
      apply hmatch i
      simp only [u,MvPolynomial.eval_X,y,Equiv.symm_apply_apply]
      exact heq
    have hc := card_image_iff.mpr hf
    obtain ⟨hle,hq1⟩ := base_bounds hk ht ht1
    have hq := ht.le.trans hle
    have h := sym t ht ht1 (S.image f) (by rwa [hc]) (by rwa [hc])
    rw [hc] at h
    exact h.trans_le (mass_image_le _ _ _ _ hf he hq hq1)


end Aux

theorem simultaneous (m N : ℕ) (hk : 2 ≤ k) : Uniform m k N :=
  uniform_aux (FractionRing (Par m k)) hk

end F6.Geo
