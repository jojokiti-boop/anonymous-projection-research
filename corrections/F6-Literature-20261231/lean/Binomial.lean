import FilterRanks

/-!
Integer comparison with the binomial recursion. No integration or real
powers are used. Tensoring a graph with itself clears the denominator.
-/
namespace Erasure
noncomputable section
open Finset Module Polynomial

def partialBinom (b j : ℕ) := ∑ i ∈ range (j+1), b.choose i

theorem partial_step (b j : ℕ) :
    partialBinom b (j+1) = partialBinom b j + b.choose (j+1) :=
  sum_range_succ _ _

theorem partial_recur (b j : ℕ) (hj : j < b) :
    (j+1)*partialBinom b (j+1) + j*partialBinom b j =
    b*partialBinom b j + ∑ i ∈ range (j+1), partialBinom b i + ∑ i ∈ range j, partialBinom b i := by
  induction j with
  | zero => rw [partial_step]; simp [partialBinom,add_comm]
  | succ j ih =>
    specialize ih (by omega)
    have c := Nat.choose_succ_right_eq b (j+1)
    have g : (j+1)*b.choose (j+1) + (j+1+1)*b.choose (j+1+1) = b*b.choose (j+1) := by
      rw [mul_comm (j+1+1),c,mul_comm (b.choose (j+1)),←add_mul,Nat.add_sub_of_le (by omega)]
    rw [sum_range_succ _ (j+1)]
    have e := partial_step b (j+1)
    have t := partial_step b j
    rw [sum_range_succ _ j] at ih ⊢
    rw [e]
    rw [t] at ih ⊢
    nlinarith

theorem old_cost (h : ℕ → ℕ) (mono : Monotone h) (q : ℕ) :
    budget h q + ∑ i ∈ range q, h i = q * h q := by
  apply Nat.sub_add_cancel
  refine le_trans (sum_le_sum (g := fun _ => h q)
    (fun _ hi => mono (Nat.le_of_lt (mem_range.mp hi)))) ?_
  simp

theorem by_blocks (h : ℕ → ℕ) (mono : Monotone h) (k j : ℕ) :
    k * ∑ i ∈ range j, h (i*k) ≤ ∑ i ∈ range (j*k), h i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, Nat.succ_mul, Nat.left_distrib,sum_range_add]
    refine Nat.add_le_add ih ?_
    have eq : k * h (j*k) = ∑ _i ∈ range k, h (j*k) := by simp
    rw [eq]
    exact sum_le_sum (fun _ _ => mono (Nat.le_add_right _ _))

theorem block_recur (h : ℕ → ℕ) (mono : Monotone h) (k b : ℕ) (hk : 0 < k)
    (rel : ∀ q, b*k*h q ≤ budget h (q+k) + budget h q) (j : ℕ) :
    b*h (j*k) + ∑ i ∈ range (j+1), h (i*k) + ∑ i ∈ range j, h (i*k) ≤
    (j+1)*h ((j+1)*k) + j*h (j*k) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.left_distrib,Nat.left_distrib,Nat.left_distrib]
  have a := old_cost h mono ((j+1)*k)
  have c := old_cost h mono (j*k)
  have t := rel (j*k)
  rw [←Nat.succ_mul,Nat.succ_eq_add_one] at t
  have u := by_blocks h mono k (j+1)
  have v := by_blocks h mono k j
  rw [← Nat.mul_assoc k b,mul_comm k b,← Nat.mul_assoc k (j+1),mul_comm k (j+1),
    ← Nat.mul_assoc k j,mul_comm k j]
  omega

theorem binomial_growth (h : ℕ → ℕ) (mono : Monotone h) (k b : ℕ) (hk : 0 < k)
    (unit : 1 ≤ h 0) (rel : ∀ q, b*k*h q ≤ budget h (q+k) + budget h q)
    (j : ℕ) (hj : j ≤ b) : partialBinom b j ≤ h (j*k) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa [partialBinom] using unit
    | succ j =>
      have r := block_recur h mono k b hk rel j
      have l := partial_recur b j hj
      have a := sum_le_sum (s := range (j+1)) (f := partialBinom b) (g := fun i => h (i*k))
        (fun i hi => ih i (mem_range.mp hi) (le_trans (le_of_lt (mem_range.mp hi)) hj))
      have c := sum_le_sum (s := range j) (f := partialBinom b) (g := fun i => h (i*k))
        (fun i hi => ih i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega))
      dsimp only at a c
      have w := Nat.mul_le_mul_left (b-j) (ih j (Nat.lt_succ_self _) (by omega))
      have e : (b-j)*partialBinom b j + j*partialBinom b j = b*partialBinom b j := by
        rw [←add_mul,Nat.sub_add_cancel (by omega)]
      have f : (b-j)*h (j*k) + j*h (j*k) = b*h (j*k) := by
        rw [←add_mul,Nat.sub_add_cancel (by omega)]
      exact Nat.le_of_mul_le_mul_left (by omega : (j+1)*partialBinom b (j+1) ≤
        (j+1)*h ((j+1)*k)) (Nat.succ_pos _)


variable {m d : ℕ} {K ι : Type*} [Field K] [Infinite K]

theorem translations (s : Fin m → K) (k : ℕ) :
    ∃ u : Fin k → K, ∀ i j a b, u i + s a = u j + s b → i = j := by
  classical
  suffices aux : ∀ E : Finset (Fin k), ∃ u : Fin k → K,
      ∀ i ∈ E, ∀ j ∈ E, ∀ a b, u i + s a = u j + s b → i = j by
    simpa using aux univ
  intro E
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i E hi ih =>
    obtain ⟨v,hv⟩ := ih
    let f (p : Fin k × Fin m × Fin m) := v p.1 + s p.2.1 - s p.2.2
    obtain ⟨x,hx⟩ := Finset.exists_notMem (univ.image f)
    let u : Fin k → K := Function.update v i x
    have ne (j) (hj : j ∈ E) (a b) : u i + s a ≠ u j + s b := by
      intro eq
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [u,h] at eq
      exact hx (mem_image.mpr ⟨(j,b,a),mem_univ _,(sub_eq_iff_eq_add.mpr eq.symm)⟩)
    refine ⟨u,?_⟩
    intro j hj l hl a b eq
    rcases mem_insert.mp hj with rfl|hj'
    · rcases mem_insert.mp hl with rfl|hl'
      · rfl
      exact (ne _ hl' _ _ eq).elim
    rcases mem_insert.mp hl with rfl|hl'
    · exact (ne _ hj' _ _ eq.symm).elim
    have t : j ≠ i := fun e => hi (e ▸ hj')
    have g : l ≠ i := fun e => hi (e ▸ hl')
    exact hv j hj' l hl' a b (by simpa [u,t,g] using eq)

def productGraph {k : ℕ} (R : Pattern m ι) (e : Fin (m*k) ≃ Fin m × Fin k) :
    Pattern (m*k) (Fin k → ι) := fun a x y =>
  R (e a).1 (x (e a).2) (y (e a).2) ∧ ∀ j, j ≠ (e a).2 → x j = y j

theorem product_cover {k : ℕ} (R : Pattern m ι) (e : Fin (m*k) ≃ Fin m × Fin k)
    (cover : ∀ a i, ∃ j, R a i j) :
    ∀ a x, ∃ y, productGraph R e a x y := by
  intro a x
  obtain ⟨j,hj⟩ := cover (e a).1 (x (e a).2)
  exact ⟨Function.update x (e a).2 j,by simp [hj],fun _ h => (Function.update_of_ne h _ _).symm⟩

omit [Infinite K] in
theorem product_mob {k : ℕ} (R : Pattern m ι) (e : Fin (m*k) ≃ Fin m × Fin k)
    (s : Fin m → K) (mob : Mobile R s d) (u : Fin k → K) :
    Mobile (productGraph R e) (fun a => u (e a).2 + s (e a).1) d := by
  intro a x y h
  obtain ⟨p,hp,t⟩ := mob _ _ _ h.1
  let v := u (e a).2
  refine ⟨fun w => (p (w (e a).2)).comp (X-C v),⟨?_,?_⟩,?_⟩
  · intro w
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_sub_C,mul_one]
    exact hp.1 _
  · intro b hb i j h
    by_cases eq : (e a).2 = (e b).2
    · have ne : (e b).1 ≠ (e a).1 := by
        intro l
        exact hb (mem_singleton.mpr (e.injective (Prod.ext l eq.symm)))
      simpa [eval_comp,v,eq] using hp.2 (e b).1 (by simpa using ne) _ _ h.1
    simp only [h.2 _ eq]
  simpa [eval_comp,v] using t

variable [Fintype ι] [Nonempty ι]

theorem block_bound (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d) (b : ℕ) (bm : m = b*(d+1)) :
    2^b ≤ Fintype.card ι := by
  obtain ⟨z,hz⟩ := (Set.finite_range s).infinite_compl.nonempty
  have mono : Monotone (heightAt R s z) := fun _ _ h =>
    Submodule.finrank_mono (larger (Finset.Subset.refl _) h _)
  have g := binomial_growth _ mono (d+1) b (Nat.succ_pos _) (space_unit R s ∅ 0 z)
    (fun q => by simpa only [bm.symm] using recurrence R s inj cover mob q z hz) b le_rfl
  rw [partialBinom,Nat.sum_range_choose] at g
  exact g.trans (by simpa [heightAt] using (space R s ∅ (b*(d+1)) z).finrank_le)

theorem graded_bound (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d) :
    2^m ≤ (Fintype.card ι)^(d+1) := by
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
  have r := block_bound (productGraph R e) w hi (product_cover R e cover)
    (product_mob R e s mob u) m rfl
  simpa [Fintype.card_fun] using r

end
end Erasure

#print axioms Erasure.graded_bound
