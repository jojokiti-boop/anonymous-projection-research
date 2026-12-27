import EvalLoss
import Gain
import Ballot

/-!
Construct all the rank data directly from graph constraints. At each
degree we take the space of all feasible tuples, which contains the
required products. A maximum over evaluation points replaces rank
over a function field.
-/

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

theorem maximum (V : K → Submodule K (ι → K)) :
    ∃ z, ∀ u, finrank K (V u) ≤ finrank K (V z) := by
  classical
  let P (a : ℕ) := ∃ u, finrank K (V u) = a
  have bound (u : K) : finrank K (V u) ≤ Fintype.card ι := by
    simpa using (V u).finrank_le
  obtain ⟨z,hz⟩ := Nat.findGreatest_spec (P := P) (bound 0) ⟨0,rfl⟩
  refine ⟨z,fun u => ?_⟩
  rw [hz]
  exact Nat.le_findGreatest (bound u) ⟨u,rfl⟩

def peak (V : K → Submodule K (ι → K)) := (maximum V).choose

theorem peak_high (V : K → Submodule K (ι → K)) (u : K) :
    finrank K (V u) ≤ finrank K (V (peak V)) := (maximum V).choose_spec u

theorem real_loss (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (E : State m) (q : ℕ) (z : K) :
    ∑ a ∈ Eᶜ, ((finrank K (space R s E q z):ℝ) - finrank K (space R s E q (s a))) ≤
      (q:ℝ) * finrank K (space R s E q z) := by
  have h := eval_loss Eᶜ s inj.injOn (space R s E q) z q (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,hp.1,rfl,fun u => ⟨p,hp,rfl⟩⟩)
  have g := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_sum] at g
  refine le_trans (sum_le_sum ?_) g
  intro a _
  exact sub_le_iff_le_add.mpr (by exact_mod_cast (show ∀ x y : ℕ, x ≤ x-y+y by intros;omega) _ _)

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

variable [Infinite K]

omit [Nonempty ι] in
theorem rank_gain (R : Pattern m ι) (s : Fin m → K)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d)
    (E : State m) (j : ℕ) (a : Fin m) (ha : a ∉ E) :
    finrank K (space R s E (d*(j+1)) (s a)) + finrank K (space R s E (d*j) (s a)) ≤
    finrank K (space R s (insert a E) (d*(j+1)) (s a)) := by
  obtain ⟨q,hq,sep⟩ := avoid_edges (R a) (space R s {a} d (s a)) (by
    intro u v r
    obtain ⟨p,hp,t⟩ := mob a u v r
    exact ⟨_,⟨p,hp,rfl⟩,t⟩)
  apply gain_full (R a) (cover a) _ _ _ (flat ha) (flat ha)
    (larger (Finset.subset_insert _ _) le_rfl _) q sep
  intro t ht
  rw [Nat.mul_succ,add_comm]
  exact times (larger (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)) le_rfl _ hq)
    (larger (Finset.subset_insert _ _) le_rfl _ ht)

def ranks (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d) :
    Data m d (Fintype.card ι) where
  h E j := finrank K (space R s E (d*j) (peak (space R s E (d*j))))
  c E j a := finrank K (space R s E (d*j) (s a))
  unit E := by exact_mod_cast space_unit R s E (d*0) (peak (space R s E (d*0)))
  cap E j := by
    exact_mod_cast (show finrank K (space R s E (d*j) (peak (space R s E (d*j)))) ≤
      Fintype.card ι by simpa using (space R s E (d*j) (peak (space R s E (d*j)))).finrank_le)
  nonneg _ _ := Nat.cast_nonneg _
  loss E j := by simpa only [Nat.cast_mul] using real_loss R s inj E (d*j) (peak (space R s E (d*j)))
  mono E j a _ := Nat.cast_le.mpr (Submodule.finrank_mono
    (larger (Finset.Subset.refl _) (Nat.mul_le_mul_left d (Nat.le_succ j)) _))
  gain E j a ha := by
    exact_mod_cast (rank_gain R s cover mob E j a ha).trans
      (peak_high (space R s (insert a E) (d*(j+1))) (s a))

theorem mobile_power (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d) :
    (3/2:ℝ)^(m/(4*d+1)) ≤ Fintype.card ι := floor_bound (ranks R s inj cover mob)

end
end Erasure

#print axioms Erasure.mobile_power
