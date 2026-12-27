import Clouds

/-!
Literal threshold bounds. The construction uses positive integer
moment nodes. A fixed node list separates all inputs of the specified
size, allowing repetitions, whenever either numerical cutoff holds.
-/

namespace Erasure
noncomputable section
open Finset

variable {m n d : ℕ}

abbrev Arrows (m n : ℕ) := Fin m → Fin (2*n) → Fin (2*n)

def edges (f : Arrows m n) : Pattern m (Fin (2*n)) := fun a i j => f a i = j

def width (m n d : ℕ) : ℕ :=
  Fintype.card (Arrows m n × Fin m × Fin (2*n) × Fin (2*n)) * d + 1

theorem width_formula (m n d : ℕ) :
    width m n d = ((2*n)^(2*n))^m * (m * (2*n * (2*n))) * d + 1 := by
  simp only [width,Arrows,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

/-- Simultaneous reduction of any collision to rank data with exactly
2n labels. The grid is chosen before either input is quantified. -/
theorem reduction (m d : ℕ) (hn : 0 < n) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i ∧ t i ≤ m * width m n d) ∧
      ∀ X Y : Multiset (Point d), X.card = n → Y.card = n →
        (∀ a, X.map (row (t a)) = Y.map (row (t a))) → X ≠ Y → Nonempty (Data m d (2*n)) := by
  let L := width m n d
  let e := Fintype.equivFin (Fin m × Fin L)
  let w (p : Fin m × Fin L) := (e p).val + 1
  have ew : Function.Injective w :=
    fun _ _ eq => e.injective (Fin.ext (Nat.add_right_cancel eq))
  let v (p : Fin m × Fin L) := (w p : ℝ)
  have ev : Function.Injective v := fun _ _ eq => ew (Nat.cast_injective eq)
  obtain ⟨x,hx⟩ := choose_grid (edges (m := m) (n := n)) v ev
    (show _ * d < L from Nat.lt_succ_self _)
  let t := fun i => w (i,x i)
  have inj : Function.Injective t := fun _ _ g => (Prod.mk.inj (ew g)).1
  have gi : Function.Injective (nodes v x) := fun _ _ g => (Prod.mk.inj (ev g)).1
  refine ⟨t,inj,fun i => ⟨Nat.succ_pos _,?_⟩,?_⟩
  · have h := (e (i,x i)).isLt
    exact Nat.le_trans (show t i ≤ Fintype.card (Fin m × Fin L) from h)
      (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  intro X Y sx sy eq ne
  obtain ⟨R,cover,p,hp,ge⟩ := realize (nodes v x) X Y sx sy ne eq
  choose f hf using cover
  have r (a i j) (h : edges f a i j) : R a i j := by
    change f a i = j at h
    exact h ▸ hf a i
  have mob := hx f ⟨p,⟨hp.1,fun a ha i j h => hp.2 a ha i j (r _ _ _ h)⟩,
    fun a i j h => ge a i j (r _ _ _ h)⟩
  letI : NeZero (2*n) := ⟨by omega⟩
  have D := ranks (edges f) _ gi (fun a i => ⟨f a i,rfl⟩) mob
  rw [Fintype.card_fin] at D
  exact ⟨D⟩

theorem literal (m d : ℕ) (hn : 0 < n)
    (cut : ((2*n:ℕ):ℝ) < (3/2:ℝ)^(m/(4*d+1))) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i) ∧
      ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card = n → Y.card = n →
      (∀ a, X.map (fun x => ∑ i, (t a:ℝ)^i.val * x i) =
            Y.map (fun x => ∑ i, (t a:ℝ)^i.val * x i)) → X = Y := by
  obtain ⟨t,inj,pos,all⟩ := reduction m d hn
  refine ⟨t,inj,fun i => (pos i).1,?_⟩
  intro X Y sx sy eq
  by_contra ne
  obtain ⟨D⟩ := all X Y sx sy eq ne
  exact cut.not_ge (floor_bound D)

theorem ballot_literal (m d a : ℕ) (hn : 0 < n) (ha : (d+1)*a ≤ m)
    (cut : (((a:ℝ)+1) * (↑(a/2:ℕ)+1) * ↑(2*n:ℕ))^2 < (2:ℝ)^a) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i) ∧
      ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card = n → Y.card = n →
      (∀ b, X.map (fun x => ∑ i, (t b:ℝ)^i.val * x i) =
            Y.map (fun x => ∑ i, (t b:ℝ)^i.val * x i)) → X = Y := by
  obtain ⟨t,inj,pos,all⟩ := reduction m d hn
  refine ⟨t,inj,fun i => (pos i).1,?_⟩
  intro X Y sx sy eq
  by_contra ne
  obtain ⟨D⟩ := all X Y sx sy eq ne
  exact cut.not_ge (ballot_power D ha)

end
end Erasure

#print axioms Erasure.literal
#print axioms Erasure.ballot_literal
