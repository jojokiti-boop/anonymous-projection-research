import Loss
import Gain

/-! Graph, polynomial spaces and edge mobility definitions from F5. -/

namespace Erasure
noncomputable section
open Polynomial Module Finset

variable {m d : ℕ} {K ι : Type*} [Field K]

abbrev Pattern (m : ℕ) (ι : Type*) := Fin m → ι → ι → Prop

def feasible (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (p : ι → K[X]) :=
  (∀ i, (p i).natDegree ≤ q) ∧
  ∀ a ∉ E, ∀ i j, R a i j → (p i).eval (s a) = (p j).eval (s a)

def evaluate (p : ι → K[X]) (z : K) := fun i => (p i).eval z

def space (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (z : K) :
    Submodule K (ι → K) where
  carrier := {f | ∃ p, feasible R s E q p ∧ evaluate p z = f}
  zero_mem' := ⟨fun _ => 0,by simp [feasible],by ext; simp [evaluate]⟩
  add_mem' := by
    rintro _ _ ⟨u,⟨hu,gu⟩,rfl⟩ ⟨v,⟨hv,gv⟩,rfl⟩
    refine ⟨fun i => u i + v i,⟨fun i => (natDegree_add_le _ _).trans
      (max_le (hu i) (hv i)),?_⟩,?_⟩
    · intro a ha i j r
      rw [eval_add,eval_add,gu a ha i j r,gv a ha i j r]
    ext i
    simp [evaluate]
  smul_mem' := by
    rintro k _ ⟨u,⟨hu,gu⟩,rfl⟩
    refine ⟨fun i => C k * u i,⟨fun i => (natDegree_C_mul_le _ _).trans (hu i),?_⟩,?_⟩
    · intro a ha i j r
      simp only [eval_mul,eval_C,gu a ha i j r]
    ext i
    simp [evaluate]

theorem larger {R : Pattern m ι} {s : Fin m → K} {E F : State m} {q r : ℕ}
    (l : E ⊆ F) (h : q ≤ r) (z : K) : space R s E q z ≤ space R s F r z := by
  rintro _ ⟨p,⟨deg,flat⟩,rfl⟩
  exact ⟨p,⟨fun i => (deg i).trans h,fun a ha => flat a (fun x => ha (l x))⟩,rfl⟩

theorem times {R : Pattern m ι} {s : Fin m → K} {E : State m} {q r : ℕ}
    {z : K} {f g} (h : f ∈ space R s E q z) (k : g ∈ space R s E r z) :
    f*g ∈ space R s E (q+r) z := by
  obtain ⟨p,⟨dp,fp⟩,rfl⟩ := h
  obtain ⟨w,⟨dw,fw⟩,rfl⟩ := k
  refine ⟨fun i => p i*w i,⟨fun i => natDegree_mul_le.trans
    (add_le_add (dp i) (dw i)),?_⟩,?_⟩
  · intro a ha i j e
    rw [eval_mul,eval_mul,fp a ha i j e,fw a ha i j e]
  ext i
  simp [evaluate]

theorem flat {R : Pattern m ι} {s : Fin m → K} {E : State m} {q : ℕ}
    {a} (ha : a ∉ E) (f) (h : f ∈ space R s E q (s a)) :
    ∀ i j, R a i j → f i = f j := by
  obtain ⟨p,⟨_,g⟩,rfl⟩ := h
  exact g a ha

variable [Fintype ι]

variable [Nonempty ι]

theorem space_unit (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (z : K) :
    1 ≤ finrank K (space R s E q z) := by
  have h : (1 : ι → K) ∈ space R s E q z :=
    ⟨fun _ => 1,by simp [feasible],by ext;simp [evaluate]⟩
  exact Module.finrank_pos_iff.mpr ⟨⟨⟨1,h⟩,0,fun eq => one_ne_zero (congrArg Subtype.val eq)⟩⟩

/-- The sole mobility condition on the rows. A different polynomial
witness may be used for each edge. -/
def Mobile (R : Pattern m ι) (s : Fin m → K) (d : ℕ) :=
  ∀ a i j, R a i j → ∃ p, feasible R s {a} d p ∧
    (p i).eval (s a) ≠ (p j).eval (s a)

end
end Erasure
