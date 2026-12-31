import Finish
import RankSeal
import Saturation

noncomputable section
namespace F6.Restart
open Set Finset
variable {ι : Type} [Fintype ι] {D : ι → ℕ} {a : ℝ} {k m : ℕ}
set_option maxHeartbeats 700000
theorem rank_ladder {C : Finset (ι → ℕ)}
    (hk : 2 ≤ k) (hN : 2 ≤ (Fintype.card ι)) (ha : 0 < a) (ha1 : a < 1)
    (hn : C.Nonempty) (sameSize : ∀ b ∈ C, ∀ c ∈ C, ∑ v, c v = ∑ v, b v)
    (saturate : ∀ b ∈ C, ∀ e : Fin (Fintype.card ι) ≃ ι, (∀ j, b (e j) = (k-1)*j.val) →
       ∀ v, D v = (k-1)*(Fintype.card ι-1))
    (order : ∀ b ∈ C, ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ j, b (e j) ≤ (k-1)*j.val)
    (h : Data m k D a C) :
    (∑ j : Fin (Fintype.card ι), (a^(k-1))^j.val) < ∑ v, ((1+a^k)/2)^((D v : ℝ)/(k:ℝ)) := by
  let L := ∑ j : Fin (Fintype.card ι), (a^(k-1))^j.val
  let f := flow k D a
  have at_a (b : ι → ℕ) : f b a = ∑ i, a^b i := by
    have hm (v : ι) : mass k D a a v = 1 := by
      unfold mass
      rw [neg_div, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    simp only [f, flow, value, hm, mul_one]
  have low (b) (hb : b ∈ C) : L ≤ f b a := by
    obtain ⟨e,he⟩ := order b hb
    rw [at_a, ← Equiv.sum_comp e (fun v => a ^ b v)]
    apply sum_le_sum
    intro j _
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le ha1.le (he j)
  have select (x : ℝ) (hx : x ∈ Set.Ioo a 1) :
      ∃ b ∈ C, (∀ c ∈ C, f b x ≤ f c x) ∧ ∃ r, 0 ≤ r ∧ HasDerivAt (f b) r x := by
    obtain ⟨c,hc,hmax,hbudget⟩ := h x hx.1 hx.2
    have hx0 := ha.trans hx.1
    have hpos (v : ι) : 0 < mass k D a x v := by unfold mass; positivity
    have hs := rows (pow_pos hx0 k) (fun v => mul_pos (pow_pos hx0 (c v)) (hpos v)) hbudget
    exact ⟨c,hc,fun z hz => prefix_min hpos hx0 hx.2 (hmax z hz),
      _,div_nonneg hs hx0.le,restart_deriv D c (by omega) hx0⟩
  by_contra! hbad
  obtain ⟨i,hi⟩ := hn
  have he : f i 1 ≤ L := by
    refine le_trans (le_of_eq ?_) hbad
    unfold f flow value mass
    refine sum_congr rfl ?_
    intro v _
    rw [one_pow, one_mul, one_pow, one_add_one_eq_two, neg_div, Real.rpow_neg (by norm_num),
      Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm, div_eq_mul_inv]
  have eq (x : ℝ) (hx : x ∈ Set.Ioo a 1) : ∃ b ∈ C, f b x = L := by
    obtain ⟨b,hb,hmin,_⟩ := select x hx
    have lo := envelope_bound C f ha hx.1.le hx.2.le (cont k D a) low
      (fun y hy => select y ⟨hy.1,hy.2.trans_lt hx.2⟩) b hb
    have up := envelope_end C f (ha.trans hx.1) hx.2 (cont k D a) hmin
      (fun y hy => select y ⟨hx.1.trans hy.1,hy.2⟩) i hi
    exact ⟨b,hb,le_antisymm (up.trans he) lo⟩

  obtain ⟨b,hb,hmin⟩ := C.exists_min_image (fun b => f b a) ⟨i,hi⟩
  have hu := envelope_end C f ha ha1 (cont k D a) hmin select i hi
  have heq : f b a = L := le_antisymm (hu.trans he) (low b hb)
  obtain ⟨e,he'⟩ := order b hb
  have ht (j : Fin (Fintype.card ι)) : b (e j) = (k-1)*j.val := by
    by_contra hne
    have gt : L < f b a := by
      rw [at_a, ← Equiv.sum_comp e (fun v => a ^ b v)]
      refine sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩
      · intro l _
        rw [← pow_mul]
        exact pow_le_pow_of_le_one ha.le ha1.le (he' l)
      · rw [← pow_mul]
        apply lt_of_le_of_lt (pow_le_pow_of_le_one ha.le ha1.le (Nat.succ_le_of_lt (lt_of_le_of_ne (he' j) hne)))
        rw [pow_succ]
        exact mul_lt_of_lt_one_right (by positivity) ha1
    exact gt.ne heq.symm
  have hd := saturate b hb e ht
  apply Saturation.no_flat_flow ha.le ha1 hk hN ((k-1)*(Fintype.card ι-1)) L
  intro x hx hx1
  obtain ⟨c,hc,hcx⟩ := eq x ⟨hx,hx1⟩
  obtain ⟨j,hj⟩ := order c hc
  have hq := Pairs.all_ladders b e ht c j hj (sameSize b hb c hc)
  unfold f flow value mass at hcx
  rw [← Equiv.sum_comp j] at hcx
  unfold flow value mass
  simp only [hq,hd,mul_comm (k-1)] at hcx ⊢
  exact hcx

end F6.Restart

namespace F6.Scan
open Finset Polynomial
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {k m : ℕ} {a : ℝ}

theorem size_max {E : Type} [AddCommGroup E] [Module K E] {C : Key ι → E}
    {P : Priority ι} {b c : ι → ℕ} (hb : Scanned K C P b) (hc : Independent K C c) :
    ∑ v, c v ≤ ∑ v, b v := by
  have h := count_dominates (fun _ => (1:ℝ)) 1 1 hb (by intros; simp [score]) hc
  simp [Restart.count] at h
  exact_mod_cast h
theorem via_rank
    (s : Fin m → K) (B : Fin m → ι → ι → Prop) (I : ι → Finset (Fin m))
    (equiv : ∀ i, Equivalence (B i)) (hsu : Function.Injective s)
    (hdc : ∀ v, (I v).card = Pairs.incidence B v)
    (cover : ∀ i v w, B i v w → v ≠ w → i ∈ I v ∧ i ∈ I w)
    (f : ι → K[X]) (hd : ∀ v, (f v).natDegree ≤ k-1)
    (hB : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (hi : Function.Injective f) (hk : 2 ≤ k) (hN : 2 ≤ Fintype.card ι)
    (ha : 0 < a) (ha1 : a < 1)
    (budget : ∀ x : ℝ, 0 < x → x < 1 → ∀ y : ι → ℝ, (∀ v,0 < y v) →
       ∀ (P : Priority ι) (b : ι → ℕ), Scanned K (column s B) P b →
       (∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p) →
       RowBudget m (fun v => (I v).card) b (x^k) (fun v => x^b v * y v)) :
    (∑ j : Fin (Fintype.card ι), (a^(k-1))^j.val) <
    ∑ v, ((1+a^k)/2)^(((I v).card : ℝ)/(k:ℝ)) := by
  classical
  let D := fun v => (I v).card
  let L := (Fintype.piFinset (fun v => range (D v + 1))).filter (fun b => ∃ P, Scanned K (column s B) P b)
  have mem (b) : b ∈ L ↔ b ≤ D ∧ ∃ P, Scanned K (column s B) P b := by
    simp only [L,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
    rfl
  have cap := column_cap s B I cover
  obtain ⟨P0,b0,hle,_,hscan,_⟩ := actual_scan (fun _ : ι => zero_lt_one)
    ha ha1 (diagonal s B) (diagonal_step s B) cap
  refine Restart.rank_ladder (C:=L) (D:=D) (m:=m) hk hN ha ha1 ⟨b0,(mem _).mpr ⟨hle,P0,hscan⟩⟩ ?_ ?_ ?_ ?_
  · intro b hb c hc
    obtain ⟨P,hp⟩ := ((mem b).mp hb).2
    obtain ⟨Q,hq⟩ := ((mem c).mp hc).2
    exact le_antisymm (size_max hp (independent hq)) (size_max hq (independent hp))
  · intro b hb e he v
    obtain ⟨P,hp⟩ := ((mem b).mp hb).2
    exact (hdc v).trans ((Pairs.sharp_prefix B equiv s hsu f hi hd hB b e he (independent hp)).2.2 v)
  · intro b hb
    obtain ⟨e,he⟩ := sorted b
    have free := prefixFree s B (independent (((mem b).mp hb).2.choose_spec))
    exact ⟨e,Restart.ordered b e he (Restart.escape_of_messages free f hd hB hi)⟩
  · intro x hx hx1
    have hx0 := ha.trans hx
    let y := Restart.mass k D a x
    have hy (v) : 0 < y v := by unfold y Restart.mass; positivity
    obtain ⟨P,b,hle,_,hb,hs,hcount⟩ := actual_scan hy hx0 hx1
      (diagonal s B) (diagonal_step s B) cap
    exact ⟨b,(mem _).mpr ⟨hle,P,hb⟩,
      fun c hc z _ => hcount c (independent (((mem c).mp hc).2.choose_spec)) z, budget x hx0 hx1 y hy P b hb hs⟩

end F6.Scan
namespace F6.Geo
open Finset Polynomial F6.Lift
variable {m k n N : ℕ} {a : ℝ}
theorem incidence_aux {V : Type} [Fintype V] (B : Fin m → V → V → Prop) (v : V)
    (S : Finset (Fin m)) (h : ∀ i, i ∈ S ↔ ∃ w, v ≠ w ∧ B i v w) :
    S.card = Pairs.incidence B v := by
  classical
  unfold Pairs.incidence
  apply congrArg Finset.card
  ext i
  rw [mem_filter, and_iff_right (mem_univ i), h]

theorem rank_moment {K : Type} [Field K] [Algebra ℝ K] {s : Fin m → K}
    (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (U : Finset K[X]) (hu : 1 < U.card) (hd : ∀ p ∈ U, p.natDegree ≤ k-1) :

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
  have eqv (i : Fin m) : Equivalence (B i) :=
    ⟨fun _ => rfl,fun h => Eq.symm h,fun h h' => Eq.trans h h'⟩
  have hdc (v : ↥U) : (I v).card = Pairs.incidence B v := by
    apply incidence_aux B v (I v)
    intro i
    rw [active_iff]
    constructor
    · rintro ⟨p,hp,hn,he⟩
      exact ⟨⟨p,hp⟩, fun h => hn (congrArg Subtype.val h.symm), he⟩
    · rintro ⟨w,hn,he⟩
      exact ⟨w.val,w.property, fun h => hn (Subtype.ext h.symm),he⟩
  intro a ha ha1
  have hh := Scan.via_rank s B I eqv hal.injective hdc cover Subtype.val hd' hB Subtype.val_injective hk hN ha ha1 bu
  rw [mass,← sum_coe_sort,g]
  simp_rw [base_power hk ha]
  rw [Fin.sum_univ_eq_sum_range (fun j => (a^(k-1))^j)] at hh
  rw [Fintype.card_coe] at hh
  exact hh

theorem rank_generic (m N : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1) :
    Generic m k N (rootBase k a) (a^(k-1)) := by
  obtain ⟨h,h1⟩ := base_bounds hk ha ha1
  exact generic_strict (FractionRing (Par m k)) hk (ha.le.trans h) h1 (by positivity)
    (pow_le_pow_left₀ ha.le h _) (fun _ hs U hu _ hd => (rank_moment hs hk U hu hd) a ha ha1)

theorem separate_rank (hk : 2 ≤ k) (ha : 0 < a) (ha1 : a < 1)
    (h : ((2*n:ℕ):ℝ)*(rootBase k a)^m ≤ g (a^(k-1)) (2*n)) : Separates m k n :=
  variable_separates (by positivity) (pow_le_one₀ ha.le ha1.le) (rank_generic m (2*n) hk ha ha1) h

end F6.Geo
