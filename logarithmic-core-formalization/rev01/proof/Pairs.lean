import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
An independent combinatorial check on the equality case of the ladder argument.
Every row is an equivalence relation. Select one representative per block.
Direct all nonrepresentatives to their representatives. The directed star
uses precisely |B|-1 edges of the complete graph on B. Counting both
orientations compares the star size to the actual meeting frequencies.
No choice of representatives is an input to the theorem.
-/
noncomputable section
open scoped Classical
namespace F6.Pairs
open Finset

variable {I V : Type} (B : I → V → V → Prop) (hB : ∀ i, Equivalence (B i))

def center (i : I) (v : V) : V :=
  Quotient.out (Quotient.mk (⟨B i,hB i⟩ : Setoid V) v)

theorem own (i : I) (v : V) : B i v (center B hB i v) :=
  Quotient.exact (s:=⟨B i,hB i⟩) (Quotient.out_eq _).symm

theorem same {i : I} {v w : V} (h : B i v w) : center B hB i v = center B hB i w :=
  congrArg Quotient.out (Quotient.sound (s:=⟨B i,hB i⟩) h)

theorem fixed (i : I) (v : V) :
    center B hB i (center B hB i v) = center B hB i v :=
  (same B hB (own B hB i v)).symm

def arm (i : I) (v w : V) : ℕ :=
  if v ≠ w ∧ center B hB i v = w then 1 else 0

def edge (i : I) (v w : V) : ℕ :=
  if v ≠ w ∧ B i v w then 1 else 0

theorem arm_bound (i : I) (v w : V) :
    arm B hB i v w + arm B hB i w v ≤ edge B i v w := by
  by_cases e : v = w
  · subst w; simp [arm,edge]
  by_cases h : B i v w
  · have a := same B hB h
    by_cases h' : center B hB i w = v
    · simp [arm,edge,e,Ne.symm e,h,a,h']
    · simp [arm,edge,e,Ne.symm e,h,h']; split <;> omega
  · have l : center B hB i v ≠ w :=
      fun he => h (he ▸ own B hB i v)
    have r : center B hB i w ≠ v :=
      fun he => h ((hB i).symm (he ▸ own B hB i w))
    simp [arm,l,r]

variable [Fintype V]

def block (i : I) (v : V) : Finset V := univ.filter (B i v)

def representatives (i : I) : Finset V := univ.image (center B hB i)

def loss (i : I) : ℕ :=
  ∑ w ∈ representatives B hB i, ((block B i w).card - 1)

theorem rep_iff (i : I) (v : V) :
    v ∈ representatives B hB i ↔ center B hB i v = v := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact fixed B hB i u
  · exact fun h => mem_image.mpr ⟨v,mem_univ _,h⟩

include hB in
theorem edge_count (i : I) (w : V) :
    ∑ v, edge B i v w = (block B i w).card - 1 := by
  have h : (univ.filter (fun v => v ≠ w ∧ B i v w)) = (block B i w).erase w := by
    ext v
    simp only [block,mem_erase,mem_filter,mem_univ,true_and]
    exact and_congr_right' ⟨(hB i).symm,(hB i).symm⟩
  simp only [edge,sum_boole,Nat.cast_id,h]
  exact card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(hB i).refl w⟩)

theorem arms_eq_loss (i : I) :
    ∑ v, ∑ w, arm B hB i v w = loss B hB i := by
  rw [sum_comm]
  unfold loss
  calc
    _ = ∑ w ∈ representatives B hB i, ∑ v, arm B hB i v w := by
      symm
      apply sum_subset (subset_univ _)
      intro w _ hn
      apply sum_eq_zero
      intro v _
      exact if_neg (fun h => hn (mem_image.mpr ⟨v,mem_univ _,h.2⟩))
    _ = _ := by
      refine sum_congr rfl ?_
      intro w hw
      have he := (rep_iff B hB i w).mp hw
      rw [← edge_count B hB]
      refine sum_congr rfl ?_
      intro v _
      have ha : center B hB i v = w ↔ B i v w :=
        ⟨fun h => h ▸ own B hB i v,fun h => (same B hB h).trans he⟩
      simp [arm,edge,ha]

theorem double_loss (i : I) :
    ∑ v, ∑ w, (arm B hB i v w + arm B hB i w v) = 2 * loss B hB i := by
  simp only [sum_add_distrib]
  rw [arms_eq_loss,sum_comm,arms_eq_loss,two_mul]

theorem twice_choose (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.succ_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    rw [mul_comm,Nat.succ_sub_one]
    exact h.symm

theorem off_diag (d : ℕ) (v : V) :
    ∑ w : V, (if v = w then 0 else d) = d*(Fintype.card V - 1) := by
  rw [← sum_erase_add _ _ (mem_univ v)]
  have h : ∀ w ∈ univ.erase v, (if v = w then 0 else d) = d :=
    fun w hw => if_neg (mem_erase.mp hw).1.symm
  rw [sum_const_nat h,card_erase_of_mem (mem_univ _),card_univ,mul_comm,if_pos rfl,add_zero]

theorem all_pairs (d : ℕ) :
    (∑ v : V, ∑ w : V, (if v = w then 0 else d)) = 2*(d*(Fintype.card V).choose 2) := by
  simp only [off_diag,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  rw [← mul_assoc 2 d,mul_comm 2 d,mul_assoc d,twice_choose]
  ring

variable [Fintype I]

def meetings (v w : V) := (univ.filter (fun i => B i v w)).card

def incidence (v : V) := (univ.filter (fun i => ∃ w, v ≠ w ∧ B i v w)).card

theorem rotate (f : I → V → V → ℕ) :
    (∑ i, ∑ v, ∑ w, f i v w) = ∑ v, ∑ w, ∑ i, f i v w := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem tight {f g : V → V → ℕ} (h : ∀ v w, f v w ≤ g v w)
    (hs : (∑ v, ∑ w, f v w) = ∑ v, ∑ w, g v w) : ∀ v w, f v w = g v w := by
  intro v w
  have hh : ∀ v ∈ univ, (∑ w, f v w) ≤ ∑ w, g v w :=
    fun v _ => sum_le_sum (fun w _ => h v w)
  have eq := (sum_eq_sum_iff_of_le hh).mp hs v (mem_univ v)
  exact (sum_eq_sum_iff_of_le (fun w _ => h v w)).mp eq w (mem_univ w)

omit [Fintype V] in
theorem edge_total (v w : V) :
    (∑ i, edge B i v w) = if v = w then 0 else meetings B v w := by
  by_cases h : v = w
  · subst w; simp [edge]
  · simp [edge,h,sum_boole,meetings]

theorem rigidity {d : ℕ}
    (cap : ∀ v w, v ≠ w → meetings B v w ≤ d)
    (sat : d*(Fintype.card V).choose 2 ≤ ∑ i, loss B hB i) :
    (∀ v w, v ≠ w → meetings B v w = d) ∧
    (∀ i v w, v ≠ w → B i v w → center B hB i v = v ∨ center B hB i v = w) := by
  let S (v w) := ∑ i, (arm B hB i v w + arm B hB i w v)
  let M (v w) := ∑ i, edge B i v w
  let H (v w : V) := if v = w then 0 else d
  have sm (v w) : S v w ≤ M v w := sum_le_sum (fun i _ => arm_bound B hB i v w)
  have mh (v w) : M v w ≤ H v w := by
    unfold M H
    rw [edge_total]
    split
    · exact le_rfl
    · exact cap v w ‹_›
  have hs : (∑ v, ∑ w, S v w) = 2 * ∑ i, loss B hB i := by
    unfold S
    rw [← rotate]
    simp_rw [double_loss, mul_sum]
  have hh : (∑ v, ∑ w, H v w) ≤ ∑ v, ∑ w, S v w := by
    rw [hs]
    exact (all_pairs (V:=V) d).le.trans (Nat.mul_le_mul_left 2 sat)
  have eq := tight (f:=S) (g:=H) (fun v w => (sm v w).trans (mh v w))
    (le_antisymm (sum_le_sum fun v _ => sum_le_sum fun w _ =>
      (sm v w).trans (mh v w)) hh)
  have sameCount (v w) : M v w = H v w := le_antisymm (mh v w) ((eq v w).ge.trans (sm v w))
  constructor
  · intro v w hvw
    simpa [M,H,edge_total,hvw] using sameCount v w
  intro i v w hvw h
  have row := (sum_eq_sum_iff_of_le
    (s:=univ) (fun j _ => arm_bound B hB j v w)).mp
    ((eq v w).trans (sameCount v w).symm) i (mem_univ i)
  by_cases h1 : center B hB i v = v
  · exact Or.inl h1
  by_cases h2 : center B hB i v = w
  · exact Or.inr h2
  simp [arm,edge,hvw,h,← same B hB h,h1,h2] at row

omit [Fintype I] in
theorem pair_blocks
    (cent : ∀ i v w, v ≠ w → B i v w → center B hB i v = v ∨ center B hB i v = w) :
    ∀ i v, (block B i v).card ≤ 2 := by
  intro i v
  have h1 : ((block B i v).erase v).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    obtain ⟨huv,hu⟩ := mem_erase.mp hu
    obtain ⟨hwv,hw⟩ := mem_erase.mp hw
    have hvu := (mem_filter.mp hu).2
    have hvw := (mem_filter.mp hw).2
    have svu := same B hB hvu
    by_contra huw
    have huw' := (hB i).trans ((hB i).symm hvu) hvw
    have ct := cent i u w huw huw'
    rw [← svu] at ct
    rcases ct with ht|ht
    · rcases cent i v w hwv.symm hvw with ha|ha
      · exact huv (ht.symm.trans ha)
      · exact huw (ht.symm.trans ha)
    · rcases cent i v u huv.symm hvu with ha|ha
      · exact hwv (ht.symm.trans ha)
      · exact huw (ha.symm.trans ht)
  have hv : v ∈ block B i v := mem_filter.mpr ⟨mem_univ _,(hB i).refl v⟩
  rw [card_erase_of_mem hv] at h1
  omega

include hB in
theorem incidence_eq (small : ∀ i v, (block B i v).card ≤ 2) (v : V) :
    incidence B v = ∑ w, ∑ i, edge B i w v := by
  rw [sum_comm]
  have rows (i : I) : (∑ w, edge B i w v) =
      if ∃ w, v ≠ w ∧ B i v w then 1 else 0 := by
    rw [edge_count B hB]
    have h := small i v
    split
    · rename_i hex
      obtain ⟨w,hvw,hb⟩ := hex
      have h2 : ¬(block B i v).card ≤ 1 := by
        intro hc
        exact hvw (card_le_one.mp hc v (mem_filter.mpr ⟨mem_univ _, (hB i).refl v⟩)
          w (mem_filter.mpr ⟨mem_univ _,hb⟩))
      omega
    · rename_i hex
      have h1 : (block B i v).card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu w hw
        have hv (a) (ha : a ∈ block B i v) : v = a :=
          Classical.byContradiction fun h' => hex ⟨a,h',(mem_filter.mp ha).2⟩
        exact (hv u hu).symm.trans (hv w hw)
      omega
  simp_rw [rows]
  rw [sum_boole,Nat.cast_id]
  rfl

/-- Pair frequencies, block sizes and all per-label incidences at saturation. -/
theorem saturation {d : ℕ}
    (cap : ∀ v w, v ≠ w → meetings B v w ≤ d)
    (sat : d*(Fintype.card V).choose 2 ≤ ∑ i, loss B hB i) :
    (∀ i v, (block B i v).card ≤ 2) ∧
    (∀ v w, v ≠ w → meetings B v w = d) ∧
    (∀ v, incidence B v = d*(Fintype.card V - 1)) := by
  obtain ⟨exactCount,cent⟩ := rigidity B hB cap sat
  have small := pair_blocks B hB cent
  refine ⟨small,exactCount,?_⟩
  intro v
  rw [incidence_eq B hB small, ← off_diag d v]
  refine sum_congr rfl ?_
  intro w _
  rw [edge_total]
  by_cases h : w = v
  · subst w; simp
  · simp [h,Ne.symm h,exactCount _ _ h]


omit [Fintype I] in
theorem ladder_size {d : ℕ} (b : V → ℕ) (e : Fin (Fintype.card V) ≃ V)
    (h : ∀ j, b (e j) = d*j.val) :
    ∑ v, b v = d * (Fintype.card V).choose 2 := by
  rw [← Equiv.sum_comp e b]
  simp_rw [h]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => j), sum_range_id, Nat.choose_two_right]

omit [Fintype I] in
theorem all_ladders {d : ℕ} (b : V → ℕ) (e : Fin (Fintype.card V) ≃ V)
    (h : ∀ j, b (e j) = d*j.val)
    (c : V → ℕ) (q : Fin (Fintype.card V) ≃ V)
    (hc : ∀ j, c (q j) ≤ d*j.val) (size : ∑ v, c v = ∑ v, b v) :
    ∀ j, c (q j) = d*j.val := by
  have eq : ∑ j, c (q j) = ∑ j : Fin (Fintype.card V), d*j.val := by
    simp_rw [← h]
    rw [Equiv.sum_comp,Equiv.sum_comp,size]
  intro j
  exact (sum_eq_sum_iff_of_le (fun j _ => hc j)).mp eq j (mem_univ _)

open Polynomial
variable {K : Type} [Field K] {d : ℕ}

omit [Fintype V] in
theorem root_bound (s : I → K) (hs : Function.Injective s)
    (f : V → K[X]) (hf : Function.Injective f) (deg : ∀ v, (f v).natDegree ≤ d)
    (hmatch : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i)) :
    ∀ v w, v ≠ w → meetings B v w ≤ d := by
  intro v w ne
  let p := f v - f w
  have hp : p ≠ 0 := sub_ne_zero.mpr (hf.ne ne)
  have hset : (univ.filter (fun i => B i v w)).image s ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    change eval (s i) (f v - f w) = 0
    rw [eval_sub,hmatch i v w (mem_filter.mp hi).2,sub_self]
  have he := card_le_card hset
  rw [card_image_of_injective _ hs] at he
  exact he.trans ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans
    ((natDegree_sub_le _ _).trans (max_le (deg v) (deg w)))))

/-- A saturated ordering of exponents suffices; we only need the inequality
from its size to the sum of row losses. The linear rank comparison itself
is not assumed to follow from the combinatorics of equivalence relations. -/
theorem spline_saturation (s : I → K) (hs : Function.Injective s)
    (f : V → K[X]) (hf : Function.Injective f) (deg : ∀ v, (f v).natDegree ≤ d)
    (hmatch : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (b : V → ℕ) (e : Fin (Fintype.card V) ≃ V) (h : ∀ j, b (e j) = d*j.val)
    (size : ∑ v, b v ≤ ∑ i, loss B hB i) :
    (∀ i v, (block B i v).card ≤ 2) ∧
    (∀ v w, v ≠ w → meetings B v w = d) ∧
    (∀ v, incidence B v = d*(Fintype.card V - 1)) := by
  rw [ladder_size b e h] at size
  exact saturation B hB (root_bound B s hs f hf deg hmatch) size

section Rigidity
variable {N k : ℕ}

def geometric (K : Type) [Field K] (d N : ℕ) : K[X] :=
  ∑ j ∈ range N, X^(d*j)

/-- Only terms 0 and 1 of the geometric series can contribute below or at d. -/
theorem first_two (hd : 0 < d) (hN : 2 ≤ N) (p : K[X]) (j : ℕ) (hj : j ≤ d) :
    (p * geometric K d N).coeff j =
      p.coeff j + (if d ≤ j then p.coeff (j-d) else 0) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold geometric
  rw [mul_sum,finset_sum_coeff,sum_range_add]
  have rem : ∑ r ∈ range t, (p * X^(d*(2+r))).coeff j = 0 := by
    refine sum_eq_zero ?_
    intro r _
    have gt : d < d*(2+r) := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < 2+r by omega) hd
    rw [coeff_mul_X_pow',if_neg (not_le.mpr (hj.trans_lt gt))]
  rw [rem,add_zero,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,
    Nat.mul_zero,pow_zero,mul_one,Nat.mul_one,coeff_mul_X_pow']

theorem geometric_coeff (hd : 0 < d) (hN : 2 ≤ N) (k : ℕ) :
    ((geometric K d N)^k).coeff 0 = 1 ∧ ((geometric K d N)^k).coeff d = (k:K) := by
  induction k with
  | zero => simp [coeff_one,hd.ne']
  | succ k ih =>
    rw [pow_succ,first_two hd hN _ 0 (Nat.zero_le d),first_two hd hN _ d le_rfl]
    simp [ih.1,ih.2,hd.ne']

theorem binomial_coeff (hd : 0 < d) (hk : d < k) (M : ℕ) :
    (((1:K[X])+X^k)^M).coeff d = 0 := by
  induction M with
  | zero => simp [coeff_one,hd.ne']
  | succ M ih =>
    rw [pow_succ,mul_add,mul_one,coeff_add,ih,coeff_mul_X_pow',if_neg (not_le.mpr hk),zero_add]

/-- The purported constant identity cannot hold at infinitely many arguments.
The exponent M on the right is arbitrary, including the saturated incidence. -/
theorem not_constant [CharZero K] (hd : 0 < d) (hk : d < k) (hN : 2 ≤ N)
    (M : ℕ) (c : K) :
    ¬ Set.Infinite {t : K | eval t (geometric K d N ^ k) =
      eval t (Polynomial.C c * (1+X^k)^M)} := by
  intro h
  have he := eq_of_infinite_eval_eq _ _ h
  have hc := (geometric_coeff (K:=K) hd hN k).2
  rw [he, coeff_C_mul,binomial_coeff hd hk,mul_zero] at hc
  exact (Nat.cast_ne_zero.mpr (hd.trans hk).ne') hc.symm

end Rigidity

/-- Converse check. A small block with a pair has no third label that
could serve as a different representative. -/
theorem reverse_count (small : ∀ i v, (block B i v).card ≤ 2)
    (exactCount : ∀ v w, v ≠ w → meetings B v w = d) :
    ∑ i, loss B hB i = d * (Fintype.card V).choose 2 := by
  have hstar (i : I) (v w : V) :
      arm B hB i v w + arm B hB i w v = edge B i v w := by
    by_cases ht : v ≠ w ∧ B i v w
    · obtain ⟨hne,h⟩ := ht
      have hx : center B hB i v = v ∨ center B hB i v = w := by
        by_cases hv : center B hB i v = v
        · exact Or.inl hv
        have hv' : v ∈ block B i v := mem_filter.mpr ⟨mem_univ _,(hB i).refl v⟩
        have hcard : ((block B i v).erase v).card ≤ 1 := by
          rw [card_erase_of_mem hv']
          have := small i v
          omega
        exact Or.inr (card_le_one.mp hcard _
          (mem_erase.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _,own B hB i v⟩⟩)
          _ (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _,h⟩⟩))
      rcases hx with hx|hx <;> simp [arm,edge,h,hne,hne.symm,← same B hB h,hx]
    · apply le_antisymm (arm_bound B hB i v w)
      simp [edge,ht]
  have he : (∑ i, ∑ v, ∑ w, (arm B hB i v w + arm B hB i w v)) =
      2*(d*(Fintype.card V).choose 2) := by
    rw [rotate,← all_pairs]
    refine sum_congr rfl (fun v _ => sum_congr rfl ?_)
    intro w _
    simp_rw [hstar,edge_total]
    split
    · rfl
    · exact exactCount v w ‹_›
  simp_rw [double_loss,← mul_sum] at he
  omega

end F6.Pairs
