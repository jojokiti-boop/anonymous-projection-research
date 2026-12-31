import Deletion
import Lift
import Kraft
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-! A direct transfer on polynomial messages, via coefficient fibers.
The moment hypothesis below concerns ordinary univariate polynomials in T.
The input labels instead carry polynomials in the deformation parameter ε.
The two variables are kept in separate operations. -/
noncomputable section
namespace F6.Geo
open Finset Polynomial
open scoped Classical
open F6.Lift

variable {F : Type} [Field F] {k m : ℕ}

abbrev Label (F : Type) [Field F] (k : ℕ) := Fin k → Polynomial F

/-- The polynomial in T encoded by the degree-r vector coefficient in ε. -/
def headPoly (r : ℕ) (x : Label F k) : Polynomial F :=
  ∑ j : Fin k, monomial j.val ((x j).coeff r)

theorem head_degree (r : ℕ) (x : Label F k) : (headPoly r x).natDegree ≤ k-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by omega)

theorem head_coeff (r : ℕ) (x : Label F k) (j : Fin k) :
    (headPoly r x).coeff j.val = (x j).coeff r := by
  unfold headPoly
  rw [finset_sum_coeff]
  simp [coeff_monomial, Fin.val_inj]

/-- Actual affine deformation of moment rows. -/
def obs (s : Fin m → F) (z : Fin m → Fin k → F) (i : Fin m) (x : Label F k) : Polynomial F :=
  ∑ j : Fin k, (C ((s i)^j.val) + X * C (z i j)) * x j

def mom (s : Fin m → F) (i : Fin m) (p : Polynomial F) : F := p.eval (s i)

theorem leading_match {s : Fin m → F} {z : Fin m → Fin k → F} {i : Fin m}
    {x y : Label F k} {r : ℕ}
    (prev : ∀ l, l < r → headPoly l x = headPoly l y)
    (eq : obs s z i x = obs s z i y) :
    mom s i (headPoly r x) = mom s i (headPoly r y) := by
  have h := congrArg (fun p : Polynomial F => p.coeff r) eq
  unfold mom headPoly
  rw [eval_finset_sum, eval_finset_sum]
  change (obs s z i x).coeff r = (obs s z i y).coeff r at h
  unfold obs at h
  cases r with
  | zero =>
    simp only [finset_sum_coeff, add_mul, mul_assoc, coeff_add, coeff_C_mul,
      coeff_X_mul_zero, add_zero] at h
    simpa only [eval_monomial, mul_comm] using h
  | succ r =>
    have hp (j : Fin k) : (x j).coeff r = (y j).coeff r := by
      rw [← head_coeff, ← head_coeff r y j, prev r (by omega)]
    simp only [finset_sum_coeff, add_mul, mul_assoc, coeff_add, coeff_C_mul,
      coeff_X_mul, hp, sum_add_distrib] at h
    simpa only [eval_monomial, mul_comm] using (add_right_cancel h)

/-- Lowest coefficient that is not constant on the current fiber. -/
def First (S : Finset (Label F k)) (r : ℕ) : Prop :=
  1 < (S.image (headPoly r)).card ∧
  ∀ l, l < r → ∀ x ∈ S, ∀ y ∈ S, headPoly l x = headPoly l y

theorem first_exists {S : Finset (Label F k)} (hS : 1 < S.card) :
    ∃ r, First S r := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hS
  have h : ∃ r, 1 < (S.image (headPoly r)).card := by
    by_contra! h
    apply hxy
    funext j
    apply Polynomial.ext
    intro r
    have he : headPoly r x = headPoly r y := by
      by_contra hne
      exact (h r).not_gt (one_lt_card.mpr
        ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,hne⟩)
    rw [← head_coeff, ← head_coeff r y j, he]
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro l hl a ha b hb
  by_contra hne
  exact Nat.find_min h hl (one_lt_card.mpr
    ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,hne⟩)

/-- Rows with at least one different partner in the current set. -/
def active {α β : Type} (u : Fin m → α → β) (S : Finset α) (x : α) : Finset (Fin m) :=
  univ.filter (fun i => ∃ y ∈ S, y ≠ x ∧ u i x = u i y)

theorem active_iff {α β : Type} (u : Fin m → α → β) (S : Finset α) (x : α) (i : Fin m) :
    i ∈ active u S x ↔ ∃ y ∈ S, y ≠ x ∧ u i x = u i y := by simp [active]

def fiber (S : Finset (Label F k)) (r : ℕ) (p : Polynomial F) :=
  S.filter (fun x => headPoly r x = p)

theorem fiber_small {S : Finset (Label F k)} {r : ℕ} (hr : First S r)
    (p : Polynomial F) : fiber S r p ⊂ S := by
  apply filter_ssubset.mpr
  obtain ⟨q,hq,u,hu,hne⟩ := one_lt_card.mp hr.1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  by_cases he : headPoly r x = p
  · exact ⟨y,hy,fun hy' => hne (he.trans hy'.symm)⟩
  · exact ⟨x,hx,he⟩

theorem fiber_pos {S : Finset (Label F k)} {r : ℕ} {p : Polynomial F}
    (hp : p ∈ S.image (headPoly r)) : 0 < (fiber S r p).card := by
  obtain ⟨x,hx,h⟩ := mem_image.mp hp
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

/-- A row with a partner is paid either inside the child or at this split. -/
theorem charge_subset (s : Fin m → F) (z : Fin m → Fin k → F)
    {S : Finset (Label F k)} {r : ℕ} (hr : First S r)
    {p : Polynomial F} {x : Label F k} (hx : x ∈ fiber S r p) :
    active (obs s z) S x ⊆
      active (mom s) (S.image (headPoly r)) p ∪ active (obs s z) (fiber S r p) x := by
  intro i hi
  obtain ⟨hx',hxq⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hyx,he⟩ := (active_iff _ _ _ _).mp hi
  by_cases h : headPoly r y = p
  · exact mem_union_right _ ((active_iff _ _ _ _).mpr
      ⟨y,mem_filter.mpr ⟨hy,h⟩,hyx,he⟩)
  · have hm := leading_match (fun l hl => hr.2 l hl x hx' y hy) he
    rw [hxq] at hm
    exact mem_union_left _ ((active_iff _ _ _ _).mpr
      ⟨_,mem_image_of_mem _ hy,h,hm⟩)

def meets (s : Fin m → F) (p q : Polynomial F) :=
  univ.filter (fun i => mom s i p = mom s i q)

theorem pair_cap {s : Fin m → F} (hs : Function.Injective s)
    {p q : Polynomial F} (hne : p ≠ q)
    (hp : p.natDegree ≤ k-1) (hq : q.natDegree ≤ k-1) :
    (meets s p q).card ≤ k-1 := by
  rw [← card_image_of_injective (meets s p q) hs]
  refine (card_le_degree_of_subset_roots (p:=p-q) ?_).trans
    ((natDegree_sub_le p q).trans (max_le hp hq))
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  apply (mem_roots (sub_ne_zero.mpr hne)).mpr
  rw [IsRoot.def, eval_sub]
  exact sub_eq_zero.mpr (mem_filter.mp hi).2

theorem sibling_cap {s : Fin m → F} (hs : Function.Injective s)
    {U : Finset (Polynomial F)} (hU : ∀ p ∈ U, p.natDegree ≤ k-1)
    {p : Polynomial F} (hp : p ∈ U) :
    (active (mom s) U p).card ≤ (k-1) * (U.card-1) := by
  have sub : active (mom s) U p ⊆ (U.erase p).biUnion (meets s p) := by
    intro i hi
    obtain ⟨q,hq,hne,he⟩ := (active_iff _ _ _ _).mp hi
    exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨hne,hq⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _q ∈ U.erase p, (k-1) := by
      exact sum_le_sum (fun q hq => pair_cap hs (mem_erase.mp hq).1.symm
        (hU _ hp) (hU q (mem_erase.mp hq).2))
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_erase_of_mem hp, Nat.mul_comm]

/-- Sum of the actual incidence weights. -/
def mass {α β : Type} (q : ℝ) (u : Fin m → α → β) (S : Finset α) : ℝ :=
  ∑ x ∈ S, q^(active u S x).card

theorem mass_singleton {α β : Type} (q : ℝ) (u : Fin m → α → β) (x : α) :
    mass q u {x} = 1 := by
  have h : active u {x} x = ∅ := by ext i; simp [active]
  simp [mass,h]

theorem head_family {S : Finset (Label F k)} {r : ℕ} :
    ∀ p ∈ S.image (headPoly r), p.natDegree ≤ k-1 := by
  intro p hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  exact head_degree r x

theorem sibling_floor {q w : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w)
    (hwq : w ≤ q^(k-1)) {s : Fin m → F} (hs : Function.Injective s)
    {U : Finset (Polynomial F)} (hU : ∀ p ∈ U, p.natDegree ≤ k-1)
    {p : Polynomial F} (hp : p ∈ U) :
    w^(U.card-1) ≤ q^(active (mom s) U p).card := by
  calc
    _ ≤ (q^(k-1))^(U.card-1) := pow_le_pow_left₀ hw hwq _
    _ = q^((k-1)*(U.card-1)) := (pow_mul q _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one hq hq1 (sibling_cap hs hU hp)

theorem fiber_bound {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (s : Fin m → F) (z : Fin m → Fin k → F) {S : Finset (Label F k)}
    {r : ℕ} (hr : First S r) (p : Polynomial F) :
    q^(active (mom s) (S.image (headPoly r)) p).card *
      mass q (obs s z) (fiber S r p) ≤
    ∑ x ∈ fiber S r p, q^(active (obs s z) S x).card := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum (fun x hx => ?_)
  rw [← pow_add]
  exact pow_le_pow_of_le_one hq hq1
    ((card_le_card (charge_subset s z hr hx)).trans (card_union_le _ _))

/-- Apply the numerical split lemma to a finite set without choosing an enumeration. -/
theorem geometric_combine {α : Type} {U : Finset α} (hu : U.Nonempty)
    {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (n : α → ℕ) (h : α → ℝ)
    (hn : ∀ p ∈ U, 0 < n p) (hh : ∀ p ∈ U, w^(U.card-1) ≤ h p) :
    g w (∑ p ∈ U, n p) + ((∑ p ∈ U, h p) - g w U.card) ≤
    ∑ p ∈ U, h p * g w (n p) := by
  have he := split_with_excess (ι:=↥U) (n:=fun p => n p.val) (h:=fun p => h p.val)
    hw hw1 (by rw [Fintype.card_coe]; exact card_pos.mpr hu)
    (fun p => hn p.val p.property)
    (fun p => by rw [Fintype.card_coe]; exact hh p.val p.property)
  rw [Fintype.card_coe, sum_coe_sort U n, sum_coe_sort U h,
    sum_coe_sort U (fun p => h p * g w (n p))] at he
  exact he

/-- The actual split preserves every unit of local excess above the geometric sum. -/
theorem split_gap {q w : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hw : 0 ≤ w) (hwq : w ≤ q^(k-1))
    {s : Fin m → F} (hs : Function.Injective s) (z : Fin m → Fin k → F)
    {S : Finset (Label F k)} {r : ℕ} (hr : First S r)
    (kids : ∀ p ∈ S.image (headPoly r),
      g w (fiber S r p).card ≤ mass q (obs s z) (fiber S r p)) :
    g w S.card +
      (mass q (mom s) (S.image (headPoly r)) - g w (S.image (headPoly r)).card)
      ≤ mass q (obs s z) S := by
  let U := S.image (headPoly r)
  let h (p : Polynomial F) := q^(active (mom s) U p).card
  let n (p : Polynomial F) := (fiber S r p).card
  have hu : U.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hr.1)
  have hw1 : w ≤ 1 := hwq.trans (pow_le_one₀ hq hq1)
  have hc : S.card = ∑ p ∈ U, n p :=
    card_eq_sum_card_fiberwise (f:= headPoly r) (fun _ hx => mem_image_of_mem _ hx)
  have hsplit : (∑ p ∈ U, ∑ x ∈ fiber S r p, q^(active (obs s z) S x).card)
      = mass q (obs s z) S :=
    sum_fiberwise_of_maps_to (g:=headPoly r) (fun _ hx => mem_image_of_mem _ hx)
      (fun x => q^(active (obs s z) S x).card)
  rw [hc, ← hsplit]
  refine (geometric_combine hu hw hw1 n h (fun _ hp => fiber_pos hp)
    (fun _ hp => sibling_floor hq hq1 hw hwq hs head_family hp)).trans ?_
  exact sum_le_sum (fun p hp =>
    (mul_le_mul_of_nonneg_left (kids p hp) (pow_nonneg hq _)).trans
      (fiber_bound hq hq1 s z hr p))

/-- The sole local inequality premise. It has no deformation parameters,
incidence covers, coefficient trees or recursive hypotheses. -/
def Local (s : Fin m → F) (k N : ℕ) (q w : ℝ) : Prop :=
  ∀ U : Finset (Polynomial F), 1 < U.card → U.card ≤ N →
    (∀ p ∈ U, p.natDegree ≤ k-1) → g w U.card ≤ mass q (mom s) U

theorem lift_weak {q w : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hw : 0 ≤ w) (hwq : w ≤ q^(k-1))
    {s : Fin m → F} (hs : Function.Injective s) (z : Fin m → Fin k → F)
    {N : ℕ} (loc : Local s k N q w) (S : Finset (Label F k)) (hN : S.card ≤ N) :
    g w S.card ≤ mass q (obs s z) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : 1 < S.card
    · obtain ⟨r,hr⟩ := first_exists h
      have hloc := loc _ hr.1 (card_image_le.trans hN) head_family
      refine (le_add_of_nonneg_right (sub_nonneg.mpr hloc)).trans
        (split_gap hq hq1 hw hwq hs z hr ?_)
      intro p _
      have hp := fiber_small hr p
      exact ih _ hp ((card_lt_card hp).le.trans hN)
    · by_cases h1 : S.card = 1
      · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
        rw [card_singleton, g_one, mass_singleton]
      · have hempty := card_eq_zero.mp (show S.card = 0 by omega)
        subst S
        simp [g_zero,mass]

/-- Quantitative transfer with potentially different local base and tail base. -/
theorem lift_two_bases {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) (hq1 : q ≤ 1)
    {s : Fin m → F} (hs : Function.Injective s) (z : Fin m → Fin k → F)
    {N : ℕ} (loc : Local s k N q (a^(k-1)))
    (S : Finset (Label F k)) (hN : S.card ≤ N) :
    g (a^(k-1)) S.card ≤ mass q (obs s z) S :=
  lift_weak (ha.le.trans haq) hq1 (pow_nonneg ha.le _)
    (pow_le_pow_left₀ ha.le haq _) hs z loc S hN

theorem lift_strict {q w : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hw : 0 ≤ w) (hwq : w ≤ q^(k-1))
    {s : Fin m → F} (hs : Function.Injective s) (z : Fin m → Fin k → F)
    {N : ℕ} (loc : ∀ U : Finset (Polynomial F), 1 < U.card → U.card ≤ N →
      (∀ p ∈ U, p.natDegree ≤ k-1) → g w U.card < mass q (mom s) U)
    (S : Finset (Label F k)) (hN : S.card ≤ N) (h : 1 < S.card) :
    g w S.card < mass q (obs s z) S := by
  have loc' : Local s k N q w := fun U hu hn hd => (loc U hu hn hd).le
  obtain ⟨r,hr⟩ := first_exists h
  have hloc := loc _ hr.1 (card_image_le.trans hN) head_family
  refine (lt_add_of_pos_right _ (sub_pos.mpr hloc)).trans_le
    (split_gap hq hq1 hw hwq hs z hr ?_)
  intro p _
  exact lift_weak hq hq1 hw hwq hs z loc' _ ((card_lt_card (fiber_small hr p)).le.trans hN)


/-- Exact transport across a relabelling. -/
theorem mass_image {α β γ δ : Type} [DecidableEq γ] (u : Fin m → α → β) (v : Fin m → γ → δ)
    (S : Finset α) (f : α → γ) (hf : Set.InjOn f ↑S)
    (he : ∀ i, ∀ x ∈ S, ∀ y ∈ S, v i (f x) = v i (f y) ↔ u i x = u i y)
    (q : ℝ) : mass q v (S.image f) = mass q u S := by
  unfold mass
  rw [sum_image hf]
  refine sum_congr rfl (fun x hx => ?_)
  have ha : active v (S.image f) (f x) = active u S x := by
    ext i
    rw [active_iff, active_iff]
    constructor
    · rintro ⟨w,hw,hne,hw'⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact ⟨y,hy,fun h => hne (congrArg f h),(he i x hx y hy).mp hw'⟩
    · rintro ⟨y,hy,hne,hy'⟩
      exact ⟨f y,mem_image_of_mem _ hy,fun h => hne (hf hy hx h),(he i x hx y hy).mpr hy'⟩
  rw [ha]

section Fraction
variable {K L : Type} [Field K] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

def proj (u : Fin m → Fin k → K) (i : Fin m) (x : Fin k → K) : K :=
  ∑ j, u i j * x j

/-- A source-field substitution carrying every row entry to the corresponding
affine deformation in the fraction field of F[ε]. -/
def Carries (ρ : K →+* L) (u : Fin m → Fin k → K) (s : Fin m → F)
    (z : Fin m → Fin k → F) : Prop :=
  ∀ i j, ρ (u i j) = algebraMap F[X] L (C ((s i)^j.val) + X * C (z i j))

private theorem numerators (R : Type) [CommRing R] [IsDomain R]
    {E : Type} [Field E] [Algebra R E] [IsFractionRing R E]
    {ι : Type} [Finite ι] (v : ι → E) :
    ∃ d : E, d ≠ 0 ∧ ∃ g : ι → R, ∀ i, algebraMap R E (g i) = d * v i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) v
  refine ⟨algebraMap R E d.val, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    d.property, ?_⟩
  have hn (i : ι) : ∃ a, algebraMap R E a = algebraMap R E d.val * v i := by
    obtain ⟨a,ha⟩ := hd i
    exact ⟨a,ha.trans (Algebra.smul_def _ _)⟩
  choose g hg using hn
  exact ⟨g,hg⟩

set_option maxHeartbeats 600000 in
/-- One nonzero common multiplier works over the entire finite set and
all coordinates. The resulting labels preserve every equality exactly. -/
theorem clear_common {ρ : K →+* L} {u : Fin m → Fin k → K}
    {s : Fin m → F} {z : Fin m → Fin k → F}
    (he : Carries ρ u s z) (S : Finset (Fin k → K)) :
    ∃ T : Finset (Label F k), T.card = S.card ∧
      ∀ q : ℝ, mass q (obs s z) T = mass q (proj u) S := by
  let v (p : ↥S × Fin k) := ρ (p.1.val p.2)
  obtain ⟨d,hd0,g,hg⟩ := numerators F[X] v
  let A := algebraMap F[X] L
  let f (x : Fin k → K) (j : Fin k) : F[X] := if hx : x ∈ S then g (⟨x,hx⟩,j) else 0
  have hf (x : Fin k → K) (hx : x ∈ S) (j : Fin k) : A (f x j) = d * ρ (x j) := by
    unfold f
    rw [dif_pos hx]
    exact hg (⟨x,hx⟩,j)
  have hin : Set.InjOn f ↑S := by
    intro x hx y hy hxy
    funext j
    apply ρ.injective
    apply mul_left_cancel₀ hd0
    rw [← hf x hx j, ← hf y hy j, hxy]
  have hobs (i : Fin m) (x : Fin k → K) (hx : x ∈ S) :
      A (obs s z i (f x)) = d * ρ (proj u i x) := by
    unfold obs proj
    rw [map_sum,map_sum,mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [map_mul, hf x hx j, map_mul, he i j]
    change A _ * (d * ρ (x j)) = d * (A _ * ρ (x j))
    exact mul_left_comm _ _ _
  refine ⟨S.image f, card_image_iff.mpr hin, mass_image (proj u) (obs s z) S f hin ?_⟩
  intro i x hx y hy
  have ha : Function.Injective A := IsFractionRing.injective _ _
  rw [← ha.eq_iff, hobs i x hx, hobs i y hy, mul_right_inj' hd0, ρ.injective.eq_iff]

/-- Quantitative transfer over a source field equipped with a substitution.
The finite configuration may depend arbitrarily on the source rows. -/
theorem source_lower {ρ : K →+* L} {u : Fin m → Fin k → K}
    {s : Fin m → F} {z : Fin m → Fin k → F} (he : Carries ρ u s z)
    {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) (hq1 : q ≤ 1)
    (hs : Function.Injective s) {N : ℕ} (loc : Local s k N q (a^(k-1)))
    (S : Finset (Fin k → K)) (hN : S.card ≤ N) :
    g (a^(k-1)) S.card ≤ mass q (proj u) S := by
  obtain ⟨T,hc,hm⟩ := clear_common he S
  rw [← hc, ← hm]
  exact lift_two_bases ha haq hq1 hs z loc T (hc.trans_le hN)

/-- An arbitrary local strict version passes through the field substitution. -/
theorem source_strict {ρ : K →+* L} {u : Fin m → Fin k → K}
    {s : Fin m → F} {z : Fin m → Fin k → F} (he : Carries ρ u s z)
    {q w : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w) (hwq : w ≤ q^(k-1))
    (hs : Function.Injective s) {N : ℕ}
    (loc : ∀ U : Finset (Polynomial F), 1 < U.card → U.card ≤ N →
      (∀ p ∈ U, p.natDegree ≤ k-1) → g w U.card < mass q (mom s) U)
    (S : Finset (Fin k → K)) (hN : S.card ≤ N) (hS : 1 < S.card) :
    g w S.card < mass q (proj u) S := by
  obtain ⟨T,hc,hm⟩ := clear_common he S
  rw [← hc, ← hm]
  exact lift_strict hq hq1 hw hwq hs z loc T (hc.trans_le hN) (hc.symm ▸ hS)

end Fraction

/-- Strict dyadic specialization. -/
def base (k : ℕ) := (Transfer.dyadic k).w 1

theorem base_pow (k n : ℕ) : (base k)^n = (Transfer.dyadic k).w n := by
  induction n with
  | zero => rw [pow_zero, (Transfer.dyadic k).at_zero]
  | succ n ih => rw [pow_succ, ih, (Transfer.dyadic k).exp_add]; rfl

theorem base_pos (k : ℕ) : 0 < base k := Real.rpow_pos_of_pos (by norm_num) _

theorem base_le (k : ℕ) : base k ≤ 1 :=
  ((Transfer.dyadic k).decreasing (show 0 ≤ 1 from Nat.zero_le 1)).trans_eq
    (Transfer.dyadic k).at_zero

theorem zero_sum {n : ℕ} (hn : 1 < n) : g 0 n = 1 := by
  calc
    g 0 n = g 0 (1 + (n-1)) := congrArg (g 0) (by omega)
    _ = 1 := by rw [g_append,g_one,pow_one,zero_mul,add_zero]

/-- Only a rank-profile premise on ordinary moment polynomials is needed. -/
def MomentProfiles (s : Fin m → F) (k N : ℕ) : Prop :=
  ∀ U : Finset (Polynomial F), 1 < U.card → U.card ≤ N →
    (∀ p ∈ U, p.natDegree ≤ k-1) →
    Profile m k (fun p : ↥U => (active (mom s) U p.val).card)

theorem profile_bound {s : Fin m → F} {N : ℕ} (hk : 2 ≤ k) (h : MomentProfiles s k N)
    (U : Finset (Polynomial F)) (hu : 1 < U.card) (hn : U.card ≤ N)
    (hd : ∀ p ∈ U, p.natDegree ≤ k-1) :
    g 0 U.card < mass (base k) (mom s) U := by
  rw [zero_sum hu, mass, ← sum_coe_sort]
  simp_rw [base_pow]
  exact kraft_strict hk (h U hu hn hd)

section Source
variable {K L : Type} [Field K] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

theorem from_profile {ρ : K →+* L} {u : Fin m → Fin k → K}
    {s : Fin m → F} {z : Fin m → Fin k → F} (he : Carries ρ u s z)
    (hk : 2 ≤ k) (hs : Function.Injective s)
    {N : ℕ} (h : MomentProfiles s k N)
    (S : Finset (Fin k → K)) (hN : S.card ≤ N) (hS : 1 < S.card) :
    1 < mass (base k) (proj u) S := by
  have ht := source_strict he (base_pos k).le (base_le k) le_rfl
    (pow_nonneg (base_pos k).le _) hs (profile_bound hk h) S hN hS
  rwa [zero_sum hS] at ht

theorem all_active_count {α β : Type} {u : Fin m → α → β} {S : Finset α}
    (hk : 0 < k) (h : 1 < mass (base k) u S)
    (hall : ∀ x ∈ S, ∀ i, ∃ y ∈ S, y ≠ x ∧ u i x = u i y) :
    2^m < S.card^k := by
  have hsum : mass (base k) u S = (S.card : ℝ) * (Transfer.dyadic k).w m := by
    calc
      _ = ∑ _x ∈ S, (Transfer.dyadic k).w m := by
        refine sum_congr rfl (fun x hx => ?_)
        have ha : active u S x = univ := by ext i; simp [active_iff,hall x hx i]
        rw [ha, card_univ, Fintype.card_fin,base_pow]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hsum] at h
  have hp := one_lt_pow₀ h hk.ne'
  rw [Transfer.scaled_power hk, lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) m),
    one_mul] at hp
  exact_mod_cast hp

theorem source_endpoint {ρ : K →+* L} {u : Fin m → Fin k → K}
    {s : Fin m → F} {z : Fin m → Fin k → F} (he : Carries ρ u s z)
    (hk : 2 ≤ k) (hs : Function.Injective s)
    {n : ℕ} (h : MomentProfiles s k (2*n)) (hbound : (2*n)^k ≤ 2^m)
    (S : Finset (Fin k → K)) (hN : S.card ≤ 2*n) (hS : 1 < S.card)
    (hall : ∀ x ∈ S, ∀ i, ∃ y ∈ S, y ≠ x ∧ proj u i x = proj u i y) : False := by
  have hlt := all_active_count (by omega) (from_profile he hk hs h S hN hS) hall
  exact (not_lt.mpr ((Nat.pow_le_pow_left hN k).trans hbound)) hlt

end Source

end F6.Geo

noncomputable section
namespace F6.Geo
open Finset Polynomial
open scoped Classical
open F6.Lift

abbrev Coord (m k : ℕ) := Fin m × Fin k
abbrev Par (m k : ℕ) := MvPolynomial (Coord m k) ℝ
def realRows {m k : ℕ} (x : Coord m k → ℝ) (i : Fin m) (j : Fin k) := x (i,j)

variable {m k : ℕ} {q w : ℝ}

/-- Finite-list inequality after specialization, preserving a lower bound
when extra collisions appear on the symbolic side. -/
theorem mass_image_le {α β γ δ : Type} [DecidableEq γ]
    (u : Fin m → α → β) (v : Fin m → γ → δ)
    (S : Finset α) (f : α → γ) (hf : Set.InjOn f ↑S)
    (he : ∀ i, ∀ x ∈ S, ∀ y ∈ S, u i x = u i y → v i (f x) = v i (f y))
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    mass q v (S.image f) ≤ mass q u S := by
  unfold mass
  rw [sum_image hf]
  refine sum_le_sum (fun x hx => pow_le_pow_of_le_one hq hq1 (card_le_card ?_))
  intro i hi
  obtain ⟨y,hy,hne,hy'⟩ := (active_iff _ _ _ _).mp hi
  exact (active_iff _ _ _ _).mpr
    ⟨f y,mem_image_of_mem _ hy,fun h => hne (hf hy hx h),he i x hx y hy hy'⟩

/-- One real Zariski open set suffices for all finite sets of sizes 2 through N.
Each product of infinite coordinate sets contains a point of that open set. -/
def Generic (m k N : ℕ) (q w : ℝ) : Prop :=
  ∃ d : Par m k, d ≠ 0 ∧
    (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
      ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
    (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
      ∀ S : Finset (Fin k → ℝ), 1 < S.card → S.card ≤ N →
      g w S.card < mass q (proj (realRows x)) S)

section Symbolic
variable (K : Type) [Field K] [Algebra (Par m k) K] [IsFractionRing (Par m k) K]

def genericRow (i : Fin m) (j : Fin k) : K :=
  algebraMap (Par m k) K (MvPolynomial.X (i,j))

theorem specialize_mass {N : ℕ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (sym : ∀ T : Finset (Fin k → K), 1 < T.card → T.card ≤ N →
      g w T.card < mass q (proj (genericRow (m:=m) K)) T) :
    Generic m k N q w := by
  let u (i : Fin m) (j : Fin k) : Par m k := MvPolynomial.X (i,j)
  choose d hne _ hsp using (fun l : ℕ => generic_projections K (Fin l) u)
  let D := ∏ l ∈ range (N+1), d l
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun l _ => hne l)
  refine ⟨D,hD,?_,?_⟩
  · intro A hA
    by_contra! h
    exact hD (MvPolynomial.funext_set A hA (fun x hx => by rw [h x hx,map_zero]))
  · intro x hx S hS hN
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
    have h := sym (S.image f) (by rwa [hc]) (by rwa [hc])
    rw [hc] at h
    exact h.trans_le (mass_image_le _ _ _ _ hf he hq hq1)

variable [Algebra ℝ K] [IsScalarTower ℝ (Par m k) K]

def coordinates (a : Coord m k) : K := algebraMap (Par m k) K (MvPolynomial.X a)

theorem independent :
    AlgebraicIndependent ℝ (coordinates (m:=m) (k:=k) K) := by
  exact (MvPolynomial.algebraicIndependent_X (Coord m k) ℝ).map'
    (f:=IsScalarTower.toAlgHom ℝ (Par m k) K)
    (IsFractionRing.injective (Par m k) K)

/-- Use the first column of the symbolic row matrix as the moment nodes.
The moving parameters can be coupled to the nodes since evaluation at ε=1
recovers every original variable. -/
theorem generic_strict {N : ℕ} (hk : 2 ≤ k)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w) (hwq : w ≤ q^(k-1))
    (loc : ∀ s : Fin m → K, AlgebraicIndependent ℝ s →
      ∀ U : Finset (Polynomial K), 1 < U.card → U.card ≤ N →
      (∀ p ∈ U, p.natDegree ≤ k-1) → g w U.card < mass q (mom s) U) :
    Generic m k N q w := by
  let f (i : Fin m) : Coord m k := (i,⟨0,by omega⟩)
  let x : Coord m k → K := coordinates K
  let s := x ∘ f
  have hi : AlgebraicIndependent ℝ x := independent K
  have hs : AlgebraicIndependent ℝ s := hi.comp f (fun _ _ he => congrArg Prod.fst he)
  let a (p : Coord m k) := (s p.1)^p.2.val
  let z (i : Fin m) (j : Fin k) := x (i,j) - a (i,j)
  obtain ⟨ρ,hρ⟩ := homotopy_embedding (K:=K) (L:=FractionRing K[X]) x a hi
  have he : Carries ρ (genericRow (m:=m) (k:=k) K) s z := fun i j => hρ (i,j)
  apply specialize_mass K hq hq1
  intro S hS hN
  exact source_strict he hq hq1 hw hwq hs.injective (loc s hs) S hN hS

theorem generic_profile {N : ℕ} (hk : 2 ≤ k)
    (loc : ∀ s : Fin m → K, AlgebraicIndependent ℝ s → MomentProfiles s k N) :
    Generic m k N (base k) 0 :=
  generic_strict K hk (base_pos k).le (base_le k) le_rfl (pow_nonneg (base_pos k).le _)
    (fun s hs => profile_bound hk (loc s hs))

end Symbolic

theorem generic_endpoint {n : ℕ} (hk : 2 ≤ k)
    (h : Generic m k (2*n) (base k) 0) (hbound : (2*n)^k ≤ 2^m) :
    ∃ d : Par m k, d ≠ 0 ∧
      (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
        ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
      (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
        ∀ S : Finset (Fin k → ℝ), 1 < S.card → S.card ≤ 2*n →
          ¬ ∀ v ∈ S, ∀ i, ∃ u ∈ S, u ≠ v ∧ proj (realRows x) i v = proj (realRows x) i u) := by
  obtain ⟨d,hd,hg,hx⟩ := h
  refine ⟨d,hd,hg,?_⟩
  intro x he S hS hN hall
  have hm := hx x he S hS hN
  rw [zero_sum hS] at hm
  exact (not_lt.mpr ((Nat.pow_le_pow_left hN k).trans hbound))
    (all_active_count (by omega) hm hall)


/-- Equality of separately observed multisets forces equality after all
common occurrences have been cancelled. No rowwise matching is chosen. -/
theorem separate {α β : Type} {u : Fin m → α → β} {n : ℕ}
    (hfree : ∀ S : Finset α, 1 < S.card → S.card ≤ 2*n →
      ¬ ∀ v ∈ S, ∀ i, ∃ a ∈ S, a ≠ v ∧ u i v = u i a)
    (A B : Multiset α) (ha : A.card = n) (hb : B.card = n)
    (he : ∀ i, A.map (u i) = B.map (u i)) : A = B := by
  induction n generalizing A B with
  | zero => rw [Multiset.card_eq_zero.mp ha, Multiset.card_eq_zero.mp hb]
  | succ n ih =>
    by_cases hc : ∃ x, x ∈ A ∧ x ∈ B
    · obtain ⟨x,hx,hy⟩ := hc
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hy
      apply (Multiset.cons_inj_right x).mpr
      apply ih (fun S hS hN => hfree S hS (by omega)) A' B'
      · simpa using ha
      · simpa using hb
      · intro i
        simpa only [Multiset.map_cons, Multiset.cons_inj_right] using he i
    · obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A.card by omega)
      obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < B.card by omega)
      let S := A.toFinset ∪ B.toFinset
      have hL (a : α) (h : a ∈ A) : a ∈ S :=
        mem_union_left _ (Multiset.mem_toFinset.mpr h)
      have hR (a : α) (h : a ∈ B) : a ∈ S :=
        mem_union_right _ (Multiset.mem_toFinset.mpr h)
      have hS : 1 < S.card :=
        one_lt_card.mpr ⟨x,hL _ hx,y,hR _ hy,fun h => hc ⟨y,h ▸ hx,hy⟩⟩
      have hN : S.card ≤ 2*(n+1) :=
        (card_union_le _ _).trans ((Nat.add_le_add A.toFinset_card_le
          B.toFinset_card_le).trans (by omega))
      exfalso
      apply hfree S hS hN
      intro v hv i
      rcases mem_union.mp hv with h | h
      · have h' := Multiset.mem_toFinset.mp h
        have hm := Multiset.mem_map_of_mem (u i) h'
        rw [he i] at hm
        obtain ⟨a,ha',he'⟩ := Multiset.mem_map.mp hm
        exact ⟨a,hR _ ha',fun h => hc ⟨v,h',h ▸ ha'⟩,he'.symm⟩
      · have h' := Multiset.mem_toFinset.mp h
        have hm := Multiset.mem_map_of_mem (u i) h'
        rw [← he i] at hm
        obtain ⟨a,ha',he'⟩ := Multiset.mem_map.mp hm
        exact ⟨a,hL _ ha',fun h => hc ⟨v,h ▸ ha',h'⟩,he'.symm⟩

/-- Fixed lists, chosen independently of the input; each row returns
the entire multiset of projected values with multiplicities. -/
def Separates (m k n : ℕ) : Prop :=
  ∃ d : Par m k, d ≠ 0 ∧
    (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
      ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
    (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
      ∀ A B : Multiset (Fin k → ℝ), A.card = n → B.card = n →
        (∀ i, A.map (proj (realRows x) i) = B.map (proj (realRows x) i)) → A = B)

theorem generic_separates {n : ℕ} (hk : 2 ≤ k)
    (h : Generic m k (2*n) (base k) 0) (hbound : (2*n)^k ≤ 2^m) :
    Separates m k n := by
  obtain ⟨d, hd, hg, hfree⟩ := generic_endpoint hk h hbound
  exact ⟨d,hd,hg,fun x hx => separate (u:=proj (realRows x)) (hfree x hx)⟩

/-- The ratio g_N/N decreases. Use a single scalar test at the largest N. -/
theorem prefix_average {a b : ℕ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (_ha : 0 < a) (hab : a ≤ b) {c : ℝ} (h : (b:ℝ)*c ≤ g w b) :
    (a:ℝ)*c ≤ g w a := by
  by_contra! hbad
  have hwc : w^a < c := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg a)
    refine lt_of_le_of_lt ?_ hbad
    change (a:ℝ)*w^a ≤ ∑ j ∈ range a, w^j
    calc
      _ = ∑ _j ∈ range a, w^a := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun j hj => pow_le_pow_of_le_one hw hw1 (mem_range.mp hj).le)
  have htail : ∀ k : ℕ, a ≤ k → g w k < (k:ℝ)*c := by
    intro k hk
    induction hk with
    | refl => exact hbad
    | @step j hj ih =>
      have ht := lt_of_le_of_lt (pow_le_pow_of_le_one hw hw1 hj) hwc
      rw [Nat.cast_succ, add_mul, one_mul]
      unfold g at *
      rw [sum_range_succ]
      exact add_lt_add ih ht
  exact h.not_gt (htail b hab)

theorem variable_separates {n : ℕ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (h : Generic m k (2*n) q w)
    (hbound : ((2*n:ℕ):ℝ)*q^m ≤ g w (2*n)) : Separates m k n := by
  obtain ⟨d,hd,hg,hx⟩ := h
  refine ⟨d,hd,hg,?_⟩
  intro x he
  apply separate (u:=proj (realRows x))
  intro S hS hN hall
  have hm := hx x he S hS hN
  have ha (v) (hv : v ∈ S) : active (proj (realRows x)) S v = univ := by
    ext i
    simp [active_iff,hall v hv i]
  have heq : mass q (proj (realRows x)) S = (S.card:ℝ) * q^m := by
    calc
      _ = ∑ _v ∈ S, q^m := sum_congr rfl (fun v hv => by rw [ha v hv,card_univ,Fintype.card_fin])
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [heq] at hm
  exact (prefix_average hw hw1 (by omega) hN hbound).not_gt hm
end F6.Geo
