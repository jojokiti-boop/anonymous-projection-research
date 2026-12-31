import Std

/-! Propagation of strict sibling mass through a finite splitting tree.
A leaf stores a duplicate-free list of its incident rows. The path may
charge one row many times. The only combinatorial premise on a leaf
is set containment: every incident row has been charged along that path.
Sibling strictness is an input, as is the construction of a valid tree. -/

namespace F6.Transfer

abbrev Rows := List Nat
abbrev Leaves := List Rows

theorem covered_length {I P : Rows} (hn : I.Nodup) (hc : I ⊆ P) :
    I.length ≤ P.length := by
  induction I generalizing P with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hn
    have hm : x ∈ P := hc (List.mem_cons.mpr (.inl rfl))
    have hs : xs ⊆ P.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro he
        exact hx (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hc (List.mem_cons.mpr (.inr hy)))
    have hle := ih hd hs
    rw [List.length_erase_of_mem hm] at hle
    have hpos := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [LE α] [LT α]

/-- Elementary ordered arithmetic needed by the argument.
Typical instance: w(n) = 2^(-n/k), with values in the positive reals. -/
structure Weight (α : Type) [Zero α] [One α] [Add α] [Mul α] [LE α] [LT α] where
  w : Nat → α
  at_zero : w 0 = 1
  exp_add : ∀ a b, w (a+b) = w a * w b
  decreasing : ∀ {a b}, a ≤ b → w b ≤ w a
  add_zero : ∀ a : α, a + 0 = a
  zero_add : ∀ a : α, 0 + a = a
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_mono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d
  mul_add : ∀ a b c : α, a * (b+c) = a*b + a*c
  mul_zero : ∀ a : α, a * 0 = 0
  mul_one : ∀ a : α, a * 1 = a
  scale : ∀ n {a b : α}, a < b → w n * a < w n * b

def mass (W : Weight α) : Leaves → α
  | [] => 0
  | I :: Is => W.w I.length + mass W Is

private theorem mass_append (W : Weight α) (A B : Leaves) :
    mass W (A ++ B) = mass W A + mass W B := by
  induction A with
  | nil => exact (W.zero_add _).symm
  | cons I Is ih => simp only [List.cons_append, mass, ih, W.add_assoc]

/-- Incoming charges, split flag, and incidence lists of descendant leaves. -/
structure Child where
  rows : Rows
  splits : Bool
  leaves : Leaves

/-- P is the list of charges already incurred on the way to the current node.
The boolean flag indicates whether this node itself splits. -/
inductive Tree (W : Weight α) : Rows → Leaves → Bool → Prop
  | leaf {P I : Rows} (hn : I.Nodup) (hc : I ⊆ P) : Tree W P [I] false
  | split {P : Rows} (C : List Child) (hs : 1 < mass W (C.map Child.rows))
      (kids : ∀ c ∈ C, Tree W (P ++ c.rows) c.leaves c.splits) :
      Tree W P (C.flatMap Child.leaves) true

variable [Std.IsPreorder α]

private theorem assemble (W : Weight α) (P : Rows) (C : List Child)
    (kids : ∀ c ∈ C, W.w (P ++ c.rows).length ≤ mass W c.leaves) :
    W.w P.length * mass W (C.map Child.rows) ≤ mass W (C.flatMap Child.leaves) := by
  induction C with
  | nil =>
    change W.w P.length * 0 ≤ 0
    rw [W.mul_zero]
    exact Std.le_refl _
  | cons c cs ih =>
    have head := kids c (List.mem_cons.mpr (.inl rfl))
    rw [List.length_append, W.exp_add] at head
    have tail := ih (fun d hd => kids d (List.mem_cons.mpr (.inr hd)))
    simp only [List.map_cons, List.flatMap_cons, mass, W.mul_add, mass_append]
    exact W.add_mono head tail

variable [Std.LawfulOrderLT α]

theorem subtree {W : Weight α} {P : Rows} {L : Leaves} {s : Bool}
    (T : Tree W P L s) :
    W.w P.length ≤ mass W L ∧ (s = true → W.w P.length < mass W L) := by
  induction T with
  | leaf hn hc =>
    simp only [mass, W.add_zero]
    exact ⟨W.decreasing (covered_length hn hc), by intro h; contradiction⟩
  | @split P C hs _ ih =>
    have hsum := assemble W P C (fun c hc => (ih c hc).1)
    have hs' := W.scale P.length hs
    rw [W.mul_one] at hs'
    have hlt := Std.lt_of_lt_of_le hs' hsum
    exact ⟨Std.le_of_lt hlt, fun _ => hlt⟩

/-- The root is a genuine split, so the inequality is strict. -/
theorem strict {W : Weight α} {L : Leaves} (T : Tree W [] L true) :
    1 < mass W L := by
  have h := (subtree T).2 rfl
  rw [List.length_nil, W.at_zero] at h
  exact h

end F6.Transfer
