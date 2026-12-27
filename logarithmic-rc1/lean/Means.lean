import Delete

/-!
Moving averages over deletion histories. The induction tracks a
linear functional, so there is no need to select one row that works
at every degree.
-/

namespace Erasure
noncomputable section
open Finset

variable {m d N : ℕ}

def nextAvg (f : State m → ℝ) (E : State m) :=
  (((m-E.card:ℕ):ℝ))⁻¹ * ∑ i ∈ Eᶜ, f (insert i E)

def avg (a : ℕ) : (State m → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (State m → ℝ) → ℝ)
    (fun f => f ∅) (fun _ F f => F (nextAvg f)) a

theorem avg_succ (a : ℕ) (f : State m → ℝ) :
    avg (a+1) f = avg a (nextAvg f) := rfl

theorem avg_mono (a : ℕ) {f g : State m → ℝ}
    (le : ∀ E, E.card = a → f E ≤ g E) : avg a f ≤ avg a g := by
  induction a generalizing f g with
  | zero => exact le ∅ rfl
  | succ a ih =>
    apply ih (f := nextAvg f) (g := nextAvg g)
    intro E e
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact sum_le_sum (fun i hi => le _ (by rw [card_insert_of_notMem (mem_compl.mp hi),e]))

theorem avg_const (a : ℕ) (ha : a ≤ m) (c : ℝ) :
    avg (m := m) a (fun _ => c) = c := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [avg_succ,← ih (by omega)] -- both sides contain the constant
    have eq (E : State m) (e : E.card = a) :
        nextAvg (fun _ => avg (m := m) a (fun _ => c)) E = c := by
      have p : 0 < ((m-a:ℕ):ℝ) := by exact_mod_cast (show 0 < m-a by omega)
      rw [nextAvg,sum_const,nsmul_eq_mul,card_left,e,← mul_assoc,inv_mul_cancel₀ p.ne',one_mul]
      exact ih (by omega)
    exact le_antisymm (avg_mono _ (fun E e => (eq E e).le))
      (avg_mono _ (fun E e => (eq E e).ge))

theorem avg_lin (a : ℕ) (f g : State m → ℝ) (x y : ℝ) :
    avg a (fun E => x*f E + y*g E) = x*avg a f + y*avg a g := by
  induction a generalizing f g with
  | zero => rfl
  | succ a ih =>
    have eq : nextAvg (fun E => x*f E + y*g E) =
        fun E => x*nextAvg f E + y*nextAvg g E := by
      funext E
      simp only [nextAvg,sum_add_distrib,← mul_sum]
      ring
    rw [avg_succ,eq,ih]
    rfl

def coeff (m d b j : ℕ) := 1-(d:ℝ)*j/((m-b:ℕ):ℝ)

def H (D : Data m d N) (b j : ℕ) := avg b (fun E => D.h E j)

theorem mean_le (D : Data m d N) {b : ℕ} (hb : b ≤ m) (j : ℕ) :
    H D b j ≤ N :=
  (avg_mono b (g := fun _ => (N:ℝ)) (fun E _ => D.cap E j)).trans_eq (avg_const b hb _)

theorem mean_nonneg (D : Data m d N) {b : ℕ} (hb : b ≤ m) (j : ℕ) :
    0 ≤ H D b j :=
  (avg_const b hb 0).symm.le.trans (avg_mono b (fun E _ => D.nonneg E j))

theorem mean_zero (D : Data m d N) {b : ℕ} (hb : b ≤ m) :
    1 ≤ H D b 0 :=
  (avg_const b hb 1).symm.le.trans (avg_mono b (fun E _ => D.unit E))

theorem local_gain (D : Data m d N) {b : ℕ} (hb : b < m) (j : ℕ)
    (E : State m) (e : E.card=b) :
    coeff m d b (j+1) * D.h E (j+1) + coeff m d b j * D.h E j ≤
    nextAvg (fun S => D.h S (j+1)) E := by
  have gain' := sum_le_sum (s := Eᶜ) (fun i hi => D.gain E j i (mem_compl.mp hi))
  rw [sum_add_distrib] at gain'
  have g := (add_le_add (remaining D E (j+1)) (remaining D E j)).trans gain'
  rw [e] at g
  have p : 0 < ((m-b:ℕ):ℝ) := by exact_mod_cast (show 0 < m-b by omega)
  rw [nextAvg,e,le_inv_mul_iff₀ p]
  refine le_trans ?_ g
  apply le_of_eq
  unfold coeff
  field_simp

theorem mean_gain (D : Data m d N) {b : ℕ} (hb : b < m) (j : ℕ) :
    coeff m d b (j+1) * H D b (j+1) + coeff m d b j * H D b j ≤ H D (b+1) (j+1) := by
  unfold H
  rw [← avg_lin,avg_succ]
  exact avg_mono _ (local_gain D hb j)

end
end Erasure
