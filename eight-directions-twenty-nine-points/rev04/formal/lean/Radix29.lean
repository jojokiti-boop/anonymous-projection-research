/-!
Adapted from the project radix proof for 25 points, retained at 26. This file checks arithmetic.
No Mathlib imports. The size-29 coefficient envelope, positional encoding
and signed polynomial nonvanishing are proved using Lean's own arithmetic.
-/
namespace Eight29.Radix

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def binom (m j : Nat) := fact m / (fact j * fact (m-j))

def cost : List (Nat × Nat) → Nat
  | [] => 1
  | (m,j)::t => binom m j * cost t

def size : List (Nat × Nat) → Nat
  | [] => 0
  | (m,_)::t => m + size t

def legal (l : List (Nat × Nat)) := ∀ p ∈ l, p.1 ≤ 28 ∧ p.2 ≤ p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hull : ∀ m j : Fin 29, j.val ≤ m.val →
    (binom m.val j.val)^28 ≤ 40116600^m.val := by decide +kernel

theorem product (l : List (Nat × Nat)) (h : legal l) :
    (cost l)^28 ≤ 40116600^(size l) := by
  induction l with
  | nil => decide
  | cons p t ih =>
    obtain ⟨m,j⟩ := p
    have hd : m ≤ 28 ∧ j ≤ m := h (m,j) (List.mem_cons_self ..)
    have ht : legal t := fun a ha => h _ (List.mem_cons_of_mem _ ha)
    rw [cost, size, Nat.mul_pow, Nat.pow_add]
    exact Nat.mul_le_mul (hull ⟨m,by omega⟩ ⟨j,by omega⟩ hd.2) (ih ht)

theorem coefficient (l : List (Nat × Nat)) (h : legal l) (s : size l ≤ 56) :
    cost l ≤ 1609341595560000 := by
  have he : (cost l)^28 ≤ 40116600^56 :=
    Nat.le_trans (product l h) (Nat.pow_le_pow_right (by decide) s)
  have hu : (cost l)^28 ≤ 1609341595560000^28 := he
  exact Nat.le_of_not_gt (fun gt => Nat.not_le_of_gt (Nat.pow_lt_pow_left gt (by decide)) hu)

theorem sharp : cost [(28,14),(28,14)] = 1609341595560000 ∧
    2^50 ≤ (1609341595560000 : Nat) ∧ (1609341595560000 : Nat) < 2^51 := by decide

def code (a b c d e : Nat) := a + 29 * (b + 29 * (c + 29 * (d + 29 * e)))

theorem digit {x y h k : Nat} (a : x < 29) (b : y < 29)
    (eq : x + 29 * h = y + 29 * k) : x = y ∧ h = k := by omega

theorem unique (a b c d e p q r s t : Fin 29)
    (eq : code a b c d e = code p q r s t) :
    a = p ∧ b = q ∧ c = r ∧ d = s ∧ e = t := by
  obtain ⟨A,E⟩ := digit a.isLt p.isLt eq
  obtain ⟨B,E⟩ := digit b.isLt q.isLt E
  obtain ⟨C,E⟩ := digit c.isLt r.isLt E
  obtain ⟨D,F⟩ := digit d.isLt s.isLt E
  exact ⟨Fin.ext A,Fin.ext B,Fin.ext C,Fin.ext D,Fin.ext F⟩

def eval : List Int → Int
  | [] => 0
  | a :: c => a + 2251799813685248 * eval c

theorem no_cancellation (c : List Int)
    (bounds : ∀ z ∈ c, -1609341595560000 ≤ z ∧ z ≤ 1609341595560000)
    (h : eval c = 0) : ∀ z ∈ c, z = 0 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have b := bounds a (List.mem_cons_self ..)
    rw [eval] at h
    have e : a = 0 ∧ eval c = 0 := by omega
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · exact h.trans e.1
    · exact ih (fun _ h => bounds _ (List.mem_cons_of_mem _ h)) e.2 z h

theorem base_is_power : (2251799813685248 : Nat) = 2^51 := by decide

theorem positive : eval [1609341595560000,-1] ≠ 0 := by decide
theorem negative : eval [2251799813685248,-1] = 0 ∧
    (28 : Nat) + 28 * 0 = 0 + 28 * 1 := by decide

#print axioms hull
#print axioms product
#print axioms coefficient
#print axioms sharp
#print axioms unique
#print axioms no_cancellation
#print axioms base_is_power
#print axioms positive
#print axioms negative
end Eight29.Radix
