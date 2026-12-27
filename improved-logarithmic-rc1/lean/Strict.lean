import Partial

namespace Erasure
noncomputable section
open Finset Module Polynomial

theorem strict_binomial (h : ℕ → ℕ) (mono : Monotone h) (d b : ℕ)
    (unit : 1 ≤ h 0) (sep : 1 < h d)
    (rel : ∀ q, b*(d+1)*h q ≤ budget h (q+(d+1)) + budget h q)
    (i : ℕ) (hi : i+1 ≤ b) :
    partialBinom b (i+1) < h ((i+1)*(d+1)) := by
  let k := d+1
  have hk : 0 < k := Nat.succ_pos _
  induction i with
  | zero =>
    have start : k < ∑ i ∈ range k, h i := by
      have t := sum_lt_sum (f := fun _ => 1) (g := h) (s := range k)
        (fun i _ => unit.trans (mono (Nat.zero_le i))) ⟨d,mem_range.mpr (Nat.lt_succ_self d),sep⟩
      simpa using t
    have r := rel 0
    change b*k*h 0 ≤ budget h (0+k) + budget h 0 at r
    rw [zero_add,show budget h 0 = 0 by simp [budget],add_zero] at r
    have l : b*k ≤ budget h k := (Nat.le_mul_of_pos_right _ unit).trans r
    have t := old_cost h mono k
    rw [partial_step]
    simp [partialBinom]
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    change k * (1+b) < k * h k
    rw [mul_add,mul_one,mul_comm k b]
    omega
  | succ i ih =>
    let j := i+1
    have hj : j < b := hi
    have r := block_recur h mono k b hk rel j
    have l := partial_recur b j hj
    have g := binomial_growth _ mono k b hk unit rel
    have a := sum_le_sum (s := range (j+1)) (f := partialBinom b) (g := fun i => h (i*k))
      (fun i h => g i (by have := mem_range.mp h; omega))
    have c := sum_le_sum (s := range j) (f := partialBinom b) (g := fun i => h (i*k))
      (fun i h => g i (by have := mem_range.mp h; omega))
    dsimp only at a c
    have gt : partialBinom b j < h (j*k) := ih (le_of_lt hj)
    have w := Nat.mul_lt_mul_of_pos_left gt (by omega : 0 < b-j)
    have e : (b-j)*partialBinom b j + j*partialBinom b j = b*partialBinom b j := by
      rw [←add_mul,Nat.sub_add_cancel (by omega)]
    have f : (b-j)*h (j*k) + j*h (j*k) = b*h (j*k) := by
      rw [←add_mul,Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_mul_lt_mul_left (by omega : (j+1)*partialBinom b (j+1) <
      (j+1)*h ((j+1)*k))

variable {m d : ℕ} {K ι : Type*} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]

theorem two_levels (R : Pattern m ι) (s : Fin m → K)
    (p : ι → K[X]) (hp : feasible R s ∅ d p) (x y : ι) (ne : p x ≠ p y) :
    ∃ z ∉ Set.range s, 1 < heightAt R s z d := by
  obtain ⟨w,hi,hw⟩ := off_list s (d+1)
  have u : ∃ i, (p x).eval (w i) ≠ (p y).eval (w i) := by
    by_contra! g
    apply sub_ne_zero.mpr ne
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p x - p y) hi
      (fun i => by rw [eval_sub,g,sub_self]) ?_
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (hp.1 x) (hp.1 y)))
  obtain ⟨i,sep⟩ := u
  refine ⟨w i,hw i,?_⟩
  have one : (1 : ι → K) ∈ space R s ∅ d (w i) :=
    ⟨fun _ => 1,by simp [feasible],by ext;simp [evaluate]⟩
  have l : Submodule.span K {(1 : ι → K)} < space R s ∅ d (w i) := by
    refine lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr one) ?_
    intro a
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (a
      (show evaluate p (w i) ∈ space R s ∅ d (w i) from ⟨p,hp,rfl⟩))
    exact sep ((congrFun hc x).symm.trans (congrFun hc y))
  have r := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_span_singleton one_ne_zero] at r
  exact r

theorem strict_block (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (b : ℕ) (pos : 0 < b) (hit : ∀ i, b*(d+1) ≤ incidence R i)
    (p : ι → K[X]) (hp : feasible R s ∅ d p) (x y : ι) (ne : p x ≠ p y) :
    2^b < Fintype.card ι := by
  obtain ⟨z,hz,sep⟩ := two_levels R s p hp x y ne
  have mono : Monotone (heightAt R s z) := fun _ _ h =>
    Submodule.finrank_mono (larger (Finset.Subset.refl _) h _)
  have g := strict_binomial _ mono d b (space_unit R s ∅ 0 z) sep
    (fun q => partial_recurrence R s inj mob q z hz _ hit) (b-1) (by omega)
  rw [Nat.sub_add_cancel pos,partialBinom,Nat.sum_range_choose] at g
  exact lt_of_lt_of_le g (by simpa [heightAt] using (space R s ∅ (b*(d+1)) z).finrank_le)

theorem strict_partial (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (D : ℕ) (pos : 0 < D) (hit : ∀ i, D ≤ incidence R i)
    (wit : Witness R s d) :
    2^D < (Fintype.card ι)^(d+1) := by
  classical
  let x : ι := Classical.arbitrary ι
  have any : ∃ a, x ∈ active R a := by
    by_contra! z
    have h := hit x
    simp [incidence,z] at h
    omega
  obtain ⟨a,ha⟩ := any
  obtain ⟨y,hy⟩ := (active_iff _ _ _).mp ha
  obtain ⟨p,hp,ng⟩ := wit
  let e := (Fintype.equivFinOfCardEq (α := Fin m × Fin (d+1)) (by simp :
    Fintype.card (Fin m × Fin (d+1)) = m*(d+1))).symm
  obtain ⟨u,hu⟩ := translations s (d+1)
  let w := fun a => u (e a).2 + s (e a).1
  have hi : Function.Injective w := by
    intro a b h
    have g := hu _ _ _ _ h
    dsimp [w] at h
    rw [g] at h
    exact e.injective (Prod.ext (inj (add_left_cancel h)) g)
  let P := fun z : Fin (d+1) → ι => (p (z 0)).comp (X-C (u 0))
  have hP : feasible (productGraph R e) w ∅ d P := by
    refine ⟨fun z => natDegree_comp_le.trans ?_,?_⟩
    · rw [natDegree_X_sub_C,mul_one]
      exact hp.1 _
    intro b _ i j h
    by_cases eq : (e b).2 = 0
    · have l := hp.2 (e b).1 (notMem_empty _) _ _ h.1
      simpa [P,eval_comp,w,eq] using l
    simp only [P,h.2 _ (Ne.symm eq)]
  have g : P (fun _ => x) ≠ P (fun _ => y) := by
    intro bad
    apply ng a x y hy
    apply Polynomial.funext
    intro z
    simpa [P,eval_comp] using congrArg (Polynomial.eval (u 0 + z)) bad
  have r := strict_block (productGraph R e) w hi (product_mob R e s mob u)
    D pos (product_hits R e hit) P hP (fun _ => x) (fun _ => y) g
  simpa [Fintype.card_fun] using r

end
end Erasure
#print axioms Erasure.strict_partial

