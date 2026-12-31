import Finish

noncomputable section
namespace F6.Geo
open Finset Polynomial
open scoped Classical
open F6.Lift
variable {k m N : ℕ}


def Good (m k N : ℕ) (K : Type) [Field K] [Algebra ℝ K] (q w E : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ w ∧ w ≤ q^(k-1) ∧ 0 ≤ E ∧
  ∀ s : Fin m → K, AlgebraicIndependent ℝ s →
  ∀ U : Finset K[X], 1 < U.card → U.card ≤ N →
  (∀ p ∈ U, p.natDegree ≤ k-1) → g w U.card + E ≤ mass q (mom s) U

def Gain (m k N : ℕ) (K : Type) [Field K] [Algebra ℝ K] : Prop :=
  ∃ d : Par m k, d ≠ 0 ∧
    (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
      ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
    (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
      ∀ S : Finset (Fin k → ℝ), 1 < S.card → S.card ≤ N →
      ∀ q w E, Good m k N K q w E →
      g w S.card + E ≤ mass q (proj (realRows x)) S)

section Aux
variable (K : Type) [Field K] [Algebra (Par m k) K] [IsFractionRing (Par m k) K]

theorem gain_aux (hk : 2 ≤ k) [Algebra ℝ K] [IsScalarTower ℝ (Par m k) K] :
    Gain m k N K := by
  let f (i : Fin m) : Coord m k := (i,⟨0,by omega⟩)
  let x : Coord m k → K := coordinates K
  let s := x ∘ f
  have hi : AlgebraicIndependent ℝ x := independent K
  have hs : AlgebraicIndependent ℝ s := hi.comp f (fun _ _ he => congrArg Prod.fst he)
  let a (p : Coord m k) := (s p.1)^p.2.val
  let z (i : Fin m) (j : Fin k) := x (i,j) - a (i,j)
  obtain ⟨ρ,hρ⟩ := homotopy_embedding (K:=K) (L:=FractionRing K[X]) x a hi
  have he : Carries ρ (genericRow (m:=m) (k:=k) K) s z := fun i j => hρ (i,j)
  have sym (q w E : ℝ) (h : Good m k N K q w E) (S : Finset (Fin k → K))
      (hS : 1 < S.card) (hN : S.card ≤ N) :
      g w S.card + E ≤ mass q (proj (genericRow (m:=m) K)) S := by
    obtain ⟨hq,hq1,hw,hwq,he0,loc⟩ := h
    obtain ⟨T,hc,hm⟩ := clear_common he S
    rw [← hc, ← hm]
    have ht : T.card ≤ N := hc.trans_le hN
    obtain ⟨r,hr⟩ := first_exists (show 1 < T.card by rwa [hc])
    have low := loc s hs _ hr.1 (card_image_le.trans ht) head_family
    refine (add_le_add le_rfl (le_sub_iff_add_le'.mpr low)).trans
      (split_gap hq hq1 hw hwq hs.injective z hr ?_)
    intro p _
    have weak : Local s k N q w := fun U hu hn hd =>
      (le_add_of_nonneg_right he0).trans (loc s hs U hu hn hd)
    exact lift_weak hq hq1 hw hwq hs.injective z weak _ ((card_lt_card (fiber_small hr p)).le.trans ht)
  let u (i : Fin m) (j : Fin k) : Par m k := MvPolynomial.X (i,j)
  choose d hne _ hsp using (fun l : ℕ => generic_projections K (Fin l) u)
  let D := ∏ l ∈ range (N+1), d l
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun l _ => hne l)
  refine ⟨D,hD,?_,?_⟩
  · intro A hA
    by_contra! h
    exact hD (MvPolynomial.funext_set A hA (fun x hx => by rw [h x hx,map_zero]))
  · intro x hx S hS hN q w E hg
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
    have h := sym q w E hg (S.image f) (by rwa [hc]) (by rwa [hc])
    rw [hc] at h
    exact h.trans (mass_image_le _ _ _ _ hf he hg.1 hg.2.1)
end Aux

abbrev Fr (m k : ℕ) := FractionRing (Par m k)
theorem gain_uniform (m N : ℕ) (hk : 2 ≤ k) : Gain m k N (Fr m k) :=
  gain_aux (Fr m k) hk

theorem use_gain {n : ℕ} (hk : 2 ≤ k) {q w E : ℝ} (h : Good m k (2*n) (Fr m k) q w E)
    (ht : ((2*n:ℕ):ℝ)*q^m < g w (2*n) + E) : Separates m k n := by
  obtain ⟨d,hd,hg,hx⟩ := gain_uniform m (2*n) hk
  refine ⟨d,hd,hg,?_⟩
  intro x he
  apply separate (u:=proj (realRows x))
  intro S hS hN hall
  have hm := hx x he S hS hN q w E h
  have ha (v) (hv : v ∈ S) : active (proj (realRows x)) S v = univ := by
    ext i
    simp [active_iff,hall v hv i]
  have heq : mass q (proj (realRows x)) S = (S.card:ℝ) * q^m := by
    calc
      _ = ∑ _v ∈ S, q^m := sum_congr rfl (fun v hv => by rw [ha v hv,card_univ,Fintype.card_fin])
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [heq] at hm
  obtain ⟨hq,hq1,hw,hqk,hE,_⟩ := h
  have hw1 := hqk.trans (pow_le_one₀ hq hq1)
  have hl : w^S.card ≤ q^m := by
    by_contra! hc
    have aux : (S.card:ℝ) * w^S.card ≤ g w S.card := by
      unfold g
      simpa using (sum_le_sum (s:=range S.card) (f:=fun _ => w^S.card)
        (g:=fun i => w^i) (fun i hi => pow_le_pow_of_le_one hw hw1 (mem_range.mp hi).le))
    have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    linarith [mul_lt_mul_of_pos_left hc hp]
  have tail (l : ℕ) (hh : S.card ≤ l) : g w l + E ≤ (l:ℝ)*q^m := by
    induction hh with
    | refl => exact hm
    | @step j hj ih =>
      have hu := (pow_le_pow_of_le_one hw hw1 hj).trans hl
      unfold g at *
      rw [sum_range_succ,Nat.cast_succ]; linarith
  exact ht.not_ge (tail _ hN)
end F6.Geo
