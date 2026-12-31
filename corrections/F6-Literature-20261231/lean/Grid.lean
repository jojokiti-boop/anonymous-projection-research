import Ranks

/-!
An elementary grid argument supplies nodes at which every relevant
edge mobility condition holds. Each coordinate has its own disjoint
grid, so collisions of nodes are excluded from the outset.
-/

namespace Erasure
noncomputable section
open Finset Polynomial

variable {m d L : ℕ} {α ι K : Type*}

abbrev Box (m L : ℕ) := Fin m → Fin L

def exchange (i : Fin m) : Box m L × Fin L ≃ Box m L × Fin L where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨f,t⟩;simp [Function.update_idem]
  right_inv := by rintro ⟨f,t⟩;simp [Function.update_idem]

theorem grid_avoid [Fintype α] (bad : α → Box m L → Prop) (a : α → Fin m)
    (bound : Fintype.card α * d < L)
    (few : ∀ e s, ∀ T : Finset (Fin L),
        (∀ t ∈ T, bad e (Function.update s (a e) t)) → T.card ≤ d) :
    ∃ s, ∀ e, ¬ bad e s := by
  classical
  letI : NeZero L := ⟨by omega⟩
  let w (e : α) (s : Box m L) := if bad e s then 1 else (0:ℕ)
  have each (e : α) : L * (∑ s, w e s) ≤ Fintype.card (Box m L) * d := by
    have l := Fintype.sum_equiv (exchange (L := L) (a e))
      (fun p => w e (Function.update p.1 (a e) p.2)) (fun p => w e p.1) (by intro; rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at l
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at l
    rw [← l]
    have g (s : Box m L) : ∑ t, w e (Function.update s (a e) t) ≤ d := by
      simp only [w,← card_filter]
      exact few e s _ (fun t ht => (mem_filter.mp ht).2)
    simpa using sum_le_sum (s := univ) (fun s _ => g s)
  by_contra! no
  have one (s : Box m L) : 1 ≤ ∑ e, w e s := by
    obtain ⟨e,h⟩ := no s
    have p := single_le_sum (f := fun e => w e s) (fun _ _ => Nat.zero_le _) (mem_univ e)
    simpa only [w,if_pos h] using p
  have g := sum_le_sum (s := univ) (fun s _ => one s)
  rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_comm] at g
  have h := sum_le_sum (s := univ) (fun e _ => each e)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  have pos : 0 < Fintype.card (Box m L) := Fintype.card_pos
  have v := (Nat.mul_le_mul_left L g).trans h
  rw [mul_left_comm,← mul_assoc,mul_comm (Fintype.card (Box m L))] at v
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right bound pos)) (by nlinarith)

variable [Field K]

def badEdge (R : Pattern m ι) (a : Fin m) (i j : ι) (d : ℕ) (s : Fin m → K) :=
  (∃ p, feasible R s {a} d p ∧ p i ≠ p j) ∧
  ∀ p, feasible R s {a} d p → (p i).eval (s a) = (p j).eval (s a)

def nodes (v : Fin m × Fin L → K) (x : Box m L) : Fin m → K :=
  fun i => v (i,x i)

theorem few_bad (R : Pattern m ι) (a : Fin m) (i j : ι) (v : Fin m × Fin L → K)
    (inj : Function.Injective v) (x : Box m L) (T : Finset (Fin L))
    (bad : ∀ t ∈ T, badEdge R a i j d (nodes v (Function.update x a t))) :
    T.card ≤ d := by
  classical
  rcases T.eq_empty_or_nonempty with emp|⟨t,ht⟩
  · simp [emp]
  obtain ⟨p,⟨deg,f⟩,ne⟩ := (bad t ht).1
  have root (u) (hu : u ∈ T) : (p i - p j).IsRoot (v (a,u)) := by
    have eq := (bad u hu).2 p ⟨deg,by
      intro b hb
      have h : b ≠ a := by simpa using hb
      simpa only [nodes,Function.update_of_ne h] using f b hb⟩
    simpa [IsRoot,nodes,eval_sub,sub_eq_zero] using eq
  let g (u : Fin L) := v (a,u)
  have gi : Function.Injective g := fun _ _ eq => (Prod.mk.inj (inj eq)).2
  have lo : T.image g ⊆ (p i - p j).roots.toFinset := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr ne)).mpr (root u hu))
  rw [← card_image_of_injective T gi]
  exact (card_le_card lo).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (deg i) (deg j)))))

def Witness (R : Pattern m ι) (s : Fin m → K) (d : ℕ) :=
  ∃ p, feasible R s ∅ d p ∧ ∀ a i j, R a i j → p i ≠ p j

theorem choose_grid [Fintype ι] [Fintype α] (family : α → Pattern m ι)
    (v : Fin m × Fin L → K) (inj : Function.Injective v)
    (size : Fintype.card (α × Fin m × ι × ι) * d < L) :
    ∃ x : Box m L, ∀ f, Witness (family f) (nodes v x) d → Mobile (family f) (nodes v x) d := by
  let b (e : α × Fin m × ι × ι) (x : Box m L) :=
    badEdge (family e.1) e.2.1 e.2.2.1 e.2.2.2 d (nodes v x)
  obtain ⟨x,ok⟩ := grid_avoid b (fun e => e.2.1) size
    (fun _ _ => few_bad _ _ _ _ _ inj _)
  refine ⟨x,?_⟩
  rintro f ⟨p,⟨deg,flatp⟩,ne⟩ a i j r
  by_contra! fail
  apply ok (f,a,i,j)
  exact ⟨⟨p,⟨deg,fun k _ => flatp k (notMem_empty _)⟩,ne _ _ _ r⟩,fail⟩

end
end Erasure
