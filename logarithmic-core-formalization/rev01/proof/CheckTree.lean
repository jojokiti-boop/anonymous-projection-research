import Tree

namespace F6.Transfer

def geometric (q : Rat) (hq : 0 < q) (hq1 : q ≤ 1) : Weight Rat where
  w n := q ^ n
  at_zero := Rat.pow_zero q
  exp_add := by
    intro a b
    induction b with
    | zero => simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
    | succ b ih =>
      rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ q b, Rat.mul_assoc]
  decreasing := by
    intro a b hab
    induction hab with
    | refl => exact Std.le_refl _
    | @step b _ ih =>
      rw [Rat.pow_succ]
      have h := Rat.mul_le_mul_of_nonneg_left hq1
        (Rat.pow_nonneg (n := b) (Std.le_of_lt hq))
      rw [Rat.mul_one] at h
      exact Rat.le_trans h ih
  add_zero := Rat.add_zero
  zero_add := Rat.zero_add
  add_assoc := Rat.add_assoc
  add_mono := fun h k => Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)
  mul_add := Rat.mul_add
  mul_zero := Rat.mul_zero
  mul_one := Rat.mul_one
  scale := fun _ _ _ h => Rat.mul_lt_mul_of_pos_left h (Rat.pow_pos hq)

/- Positive control: repeated row 0 on two paths. This tests only
the abstract transfer argument with a rational weight. -/
def a : Weight Rat := geometric (3/4) (by decide +kernel) (by decide +kernel)
def b : Weight Rat := geometric (1/2) (by decide +kernel) (by decide +kernel)
def pair : List Child := [⟨[0,1],false,[[0,1]]⟩, ⟨[0,1],false,[[0,1]]⟩]
def root : List Child := [⟨[0],false,[[0]]⟩, ⟨[0],true,[[0,1],[0,1]]⟩]

theorem passing : Tree a [] [[0],[0,1],[0,1]] true := by
  apply Tree.split root (by decide +kernel)
  intro c hc
  simp [root] at hc
  rcases hc with rfl | rfl
  · exact Tree.leaf (by decide +kernel) (by simp)
  · apply Tree.split pair (by decide +kernel)
    intro d hd
    simp [pair] at hd
    subst d
    apply Tree.leaf (by decide +kernel)
    intro i hi
    simp at hi ⊢
    exact hi

example : 1 < mass a [[0],[0,1],[0,1]] := strict passing
example : mass a [[0],[0,1],[0,1]] = 15/8 := by decide +kernel

/- Negative controls. Equal sibling mass at q=1/2 does not force strictness.
Repeated charges covering the wrong row are not a valid cover. -/
example : mass b [[0],[0]] = 1 := by decide +kernel
example : ¬ Tree b [] [[0],[0]] true := by
  intro h
  exact (by decide +kernel : ¬ 1 < mass b [[0],[0]]) (strict h)
example : ¬ ([0,1] : Rows) ⊆ [0,0] := by
  intro hc
  have h := hc (by decide +kernel : (1 : Nat) ∈ [0,1])
  simp at h

#print axioms covered_length
#print axioms subtree
#print axioms strict
#print axioms passing
#check strict
end F6.Transfer
