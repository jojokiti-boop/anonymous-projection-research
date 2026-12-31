import Split20Target

open F18 F19
noncomputable section
namespace F20

theorem splitClaim : SplitClaim := by
  intro n w hw h
  obtain ⟨a,ha⟩ := h
  let p (i) := if 0 < w i then i else a
  let fiber (j) := Finset.univ.filter (fun i => p i = j)
  let d (j) := w j / (fiber j).card
  have pd (i) : 0 < d (p i) := by
    apply div_pos
    · by_cases hi : 0 < w i <;> simp [p,hi,ha]
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩⟩)
  refine ⟨p, d ∘ p, pd, ?_⟩
  intro f
  calc
    _ = ∑ i, ∑ j, if p i = j then d j * f j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Fintype.sum_ite_eq (p i) (fun j => d j * f j)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      change (fiber j).card * d j * f j = w j * f j
      rcases (hw j).eq_or_lt with h0|hp
      · simp [d,← h0]
      · have hj : j ∈ fiber j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p,hp]⟩
        have ne : ((fiber j).card : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j,hj⟩)).ne'
        rw [show d j = _ from rfl, mul_div_cancel₀ _ ne]

private theorem positiveOther {n m : ℕ} (a : Fin m)
    (x y : Fin n → ℝ) (X Y : Fin m → Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : agree (x,y) X Y)
    (h : ∃ i, 0 < x i) : ∃ i, 0 < y i := by
  obtain ⟨i,hi⟩ := h
  have pos : 0 < ∑ j, if X a j = X a i then x j else 0 :=
    Finset.sum_pos' (fun j _ => by split <;> simp [hx j])
      ⟨i,Finset.mem_univ _,by simpa⟩
  rw [ha a (X a i)] at pos
  by_contra no
  push Not at no
  exact (not_lt.mpr (Finset.sum_nonpos (fun j _ => by split <;> simp [no j]))) pos

private theorem splitReports {n m} (w z : Fin n → ℝ)
    (p : Fin n → Fin n) (h : ∀ f : Fin n → ℝ, (∑ i, z i * f (p i)) = ∑ i, w i * f i)
    (X : Fin m → Fin n → ℝ) (a : Fin m) (t : ℝ) :
    (∑ i, if X a (p i) = t then z i else 0) = ∑ i, if X a i = t then w i else 0 := by
  simpa [mul_ite] using h (fun i => if X a i = t then 1 else 0)

/-- When there are no report rows even a one-sided zero population
must be treated. Apply the strict test to w+1 and to 1, then subtract. -/
private theorem no_rows {k m : ℕ} (H : Fin m → Fin k → ℝ) (empty : ¬ Nonempty (Fin m))
    (h : ∀ X Y : Fin 5 → Fin k → ℝ, ∀ w ∈ admissible true 5,
      agree w (reports H X) (reports H Y) → moments w X Y)
    (X Y : Fin 5 → Fin k → ℝ) (w : Masses 5) (hw : w ∈ nonnegative 5) :
    moments w X Y := by
  let ones : Masses 5 := (fun _ => 1, fun _ => 1)
  have vac (z : Masses 5) : agree z (reports H X) (reports H Y) :=
    fun j => False.elim (empty ⟨j⟩)
  have h1 : ones ∈ admissible true 5 := ⟨fun _ => one_pos,fun _ => one_pos⟩
  have h2 : w + ones ∈ admissible true 5 :=
    ⟨fun i => add_pos_of_nonneg_of_pos (hw.1 i) one_pos,
     fun i => add_pos_of_nonneg_of_pos (hw.2 i) one_pos⟩
  intro a b
  have e := h X Y (w + ones) h2 (vac _) a b
  have t := h X Y ones h1 (vac _) a b
  unfold equalSum at e t
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply, add_mul, Finset.sum_add_distrib,t] at e
  exact add_right_cancel e

theorem strictFiveClaim : StrictFiveClaim := by
  obtain ⟨T,hT,e⟩ := rationalFiveClaim true
  refine ⟨T,hT,?_⟩
  intro k m H
  rw [← e k m H]
  constructor
  · intro h X Y w hw
    exact h X Y w ⟨fun i => (hw.1 i).le, fun i => (hw.2 i).le⟩
  intro h X Y w hw ha
  by_cases slots : Nonempty (Fin m)
  · obtain ⟨j⟩ := slots
    by_cases mass : ∃ i, 0 < w.1 i
    · have other := positiveOther j w.1 w.2 _ _ hw.1 ha mass
      obtain ⟨p,z,hz,sp⟩ := splitClaim 5 w.1 hw.1 mass
      obtain ⟨q,t,ht,sq⟩ := splitClaim 5 w.2 hw.2 other
      have rep : agree (z,t) (reports H (X ∘ p)) (reports H (Y ∘ q)) := by
        intro l a
        exact (splitReports _ _ _ sp (reports H X) l a).trans
          ((ha l a).trans (splitReports _ _ _ sq (reports H Y) l a).symm)
      intro a b
      have eq := h (X ∘ p) (Y ∘ q) (z,t) ⟨hz,ht⟩ rep a b
      unfold equalSum
      rw [← sp (fun i => X i a * X i b),← sq (fun i => Y i a * Y i b)]
      exact eq
    · have other : ¬ ∃ i, 0 < w.2 i := fun e => mass
        (positiveOther j w.2 w.1 (reports H Y) (reports H X)
          hw.2 (fun l a => (ha l a).symm) e)
      push Not at mass other
      have left (i) : w.1 i = 0 := le_antisymm (mass i) (hw.1 i)
      have right (i) : w.2 i = 0 := le_antisymm (other i) (hw.2 i)
      intro a b
      simp [equalSum,left,right]
  · exact no_rows H slots h X Y w hw
end F20
