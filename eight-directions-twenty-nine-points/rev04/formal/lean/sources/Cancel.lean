import Link
import Mathlib.Data.Multiset.UnionInter

/-!
Cancellation and the exact-size test. All ranks here are ranks of real linear maps.
This file gives equivalences. It does not prove the rank condition for the explicit list.
-/

noncomputable section
namespace Eight24

/-- Multiplicities survive on each side. A cancelled pair has disjoint supports. -/
def CancelledCollision (D : Forms) (A B : Multiset Plane) : Prop :=
  0 < A.card ∧ A.card = B.card ∧ Disjoint A B ∧
    ∀ i, A.map (D i) = B.map (D i)

def NoCancelled (D : Forms) (N : ℕ) : Prop :=
  ¬ ∃ A B : Multiset Plane, A.card ≤ N ∧ CancelledCollision D A B

/-- Subtract common occurrences in point space before taking each observation. -/
theorem cancel_common (D : Forms) (A B : Multiset Plane)
    (ne : A ≠ B) (h : ∀ i, A.map (D i) = B.map (D i)) :
    ∃ X Y : Multiset Plane, X.card ≤ A.card ∧ CancelledCollision D X Y := by
  classical
  have a := Multiset.sub_add_inter A B
  have b := Multiset.sub_add_inter B A
  rw [Multiset.inter_comm B A] at b
  have eq (i : Fin 8) : (A - B).map (D i) = (B - A).map (D i) := by
    have hh : (A - B + (A ∩ B)).map (D i) = (B - A + (A ∩ B)).map (D i) := by
      rw [a, b, h i]
    rw [Multiset.map_add, Multiset.map_add] at hh
    exact Multiset.add_left_inj.mp hh
  have cards : (A - B).card = (B - A).card := by
    simpa only [Multiset.card_map] using congrArg Multiset.card (eq 0)
  refine ⟨A - B, B - A, Multiset.card_le_card (Multiset.sub_le_self _ _),
    ?_, cards, ?_, eq⟩
  · apply Multiset.card_pos.mpr
    intro x
    have y := Multiset.card_eq_zero.mp (cards.symm.trans (Multiset.card_eq_zero.mpr x))
    exact ne (a.symm.trans (by rw [x, ← y]; exact b))
  · apply Multiset.disjoint_left.mpr
    intro v hv hw
    exact (not_lt_of_ge (Multiset.mem_sub.mp hv).le) (Multiset.mem_sub.mp hw)
#print axioms cancel_common

theorem through_iff_no_cancelled (D : Forms) (N : ℕ) :
    SeparatesThrough D N ↔ NoCancelled D N := by
  constructor
  · rintro sep ⟨A, B, size, pos, cards, dis, eq⟩
    have e := sep A B size (cards ▸ size) eq
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
    exact Multiset.disjoint_left.mp dis hv (e ▸ hv)
  · intro no A B size _ eq
    by_contra ne
    obtain ⟨X,Y,hX,hXY⟩ := cancel_common D A B ne eq
    exact no ⟨X,Y,hX.trans size,hXY⟩
#print axioms through_iff_no_cancelled

theorem rank_iff_no_cancelled (D : Forms) (N : ℕ) :
    RankTest D N ↔ NoCancelled D N :=
  (rank_iff_through D N).trans (through_iff_no_cancelled D N)
#print axioms rank_iff_no_cancelled

theorem fixed_iff_no_cancelled :
    RankTest fixed 24 ↔ ¬ ∃ A B : Multiset Plane, A.card ≤ 24 ∧
      0 < A.card ∧ A.card = B.card ∧ Disjoint A B ∧
      ∀ i, A.map (fixed i) = B.map (fixed i) :=
  rank_iff_no_cancelled fixed 24
#print axioms fixed_iff_no_cancelled

/-- One size only. The condition includes every tuple of per-row permutations. -/
def RankAt (D : Forms) (n : ℕ) : Prop :=
  ∀ ρ : Match n, ∃ σ : Equiv.Perm (Fin n),
    Module.finrank ℝ (LinearMap.range (obs D ρ)) =
    Module.finrank ℝ (LinearMap.range ((obs D ρ).prod (same σ)))

/-- A uniform label match on the entire kernel, even when observations repeat. -/
theorem rank_at_forces (D : Forms) (n : ℕ) (r : RankAt D n) (ρ : Match n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ p ∈ LinearMap.ker (obs D ρ), ∀ j, p.1 j = p.2 (σ j) := by
  obtain ⟨σ,he⟩ := r ρ
  let f := obs D ρ
  let g := same σ
  have hle : LinearMap.ker (f.prod g) ≤ LinearMap.ker f := by
    rw [LinearMap.ker_prod]
    exact inf_le_left
  have hk : LinearMap.ker (f.prod g) = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h₁ := f.finrank_range_add_finrank_ker
    have h₂ := (f.prod g).finrank_range_add_finrank_ker
    change Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ (LinearMap.range (f.prod g)) at he
    rw [he] at h₁
    exact Nat.add_left_cancel (h₂.trans h₁.symm)
  refine ⟨σ, fun p hp j => ?_⟩
  have h : p ∈ LinearMap.ker (f.prod g) := by rw [hk]; exact hp
  have hs : g p = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp h)
  exact sub_eq_zero.mp (congrFun hs j)
#print axioms rank_at_forces

theorem lift_matching (D : Forms) (n : ℕ) (A B : Multiset Plane)
    (ha : A.card = n) (hb : B.card = n)
    (h : ∀ i, A.map (D i) = B.map (D i)) :
    ∃ (x y : Fin n → Plane) (ρ : Match n), bag x = A ∧ bag y = B ∧
      (x,y) ∈ LinearMap.ker (obs D ρ) := by
  obtain ⟨x,hx⟩ := bag_of_size A n ha
  obtain ⟨y,hy⟩ := bag_of_size B n hb
  have hmatch (i : Fin 8) :
      ∃ e : Equiv.Perm (Fin n), ∀ j, D i (x j) = D i (y (e j)) := by
    apply match_bags (⇑(D i) ∘ x) (⇑(D i) ∘ y)
    simpa only [← hx, ← hy, bag, Multiset.map_map] using h i
  choose ρ hr using hmatch
  refine ⟨x,y,ρ,hx,hy,LinearMap.mem_ker.mpr ?_⟩
  funext i j
  exact sub_eq_zero.mpr (hr i j)
#print axioms lift_matching

/-- Padding uses the same extra occurrences on the two sides. -/
theorem exact_size_iff_through (D : Forms) (N : ℕ) :
    (∀ A B : Multiset Plane, A.card = N → B.card = N →
      (∀ i, A.map (D i) = B.map (D i)) → A = B) ↔ SeparatesThrough D N := by
  constructor
  · intro sep A B size _ eq
    have c : B.card = A.card := by simpa using congrArg Multiset.card (eq 0).symm
    let E := Multiset.replicate (N - A.card) (0 : Plane)
    have ha : (A + E).card = N := by
      rw [Multiset.card_add, Multiset.card_replicate, Nat.add_sub_of_le size]
    have hb : (B + E).card = N := by rw [Multiset.card_add, c, ← Multiset.card_add]; exact ha
    apply Multiset.add_left_inj.mp (sep (A+E) (B+E) ha hb ?_)
    intro i
    rw [Multiset.map_add, Multiset.map_add, eq i]
  · exact fun sep A B ha hb => sep A B ha.le hb.le
#print axioms exact_size_iff_through

theorem rank_at_iff_rank_test (D : Forms) (N : ℕ) :
    RankAt D N ↔ RankTest D N := by
  constructor
  · intro r
    apply rank_of_through
    apply (exact_size_iff_through D N).mp
    intro A B ha hb h
    obtain ⟨x,y,ρ,hx,hy,hp⟩ := lift_matching D N A B ha hb h
    obtain ⟨σ,hs⟩ := rank_at_forces D N r ρ
    exact hx.symm.trans ((perm_bags x y σ (hs (x,y) hp)).trans hy)
  · exact fun r => r N le_rfl
#print axioms rank_at_iff_rank_test

theorem fixed_at_iff_no_cancelled : RankAt fixed 24 ↔ NoCancelled fixed 24 :=
  (rank_at_iff_rank_test fixed 24).trans fixed_iff_no_cancelled
#print axioms fixed_at_iff_no_cancelled


/-- A single *uniformly* forced pair, allowed to depend on n and the row matchings. -/
def ForcedPair (D : Forms) (N : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ N → ∀ ρ : Match n,
    ∃ j k : Fin n, ∀ p ∈ LinearMap.ker (obs D ρ), p.1 j = p.2 k

theorem mem_bag_label {n : ℕ} (x : Fin n → Plane) (j : Fin n) : x j ∈ bag x :=
  Multiset.mem_map.mpr ⟨j, by simp, rfl⟩

theorem rank_iff_forced_pair (D : Forms) (N : ℕ) :
    RankTest D N ↔ ForcedPair D N := by
  constructor
  · intro r n pos size ρ
    obtain ⟨σ,hs⟩ := rank_at_forces D n (r n size) ρ
    let j : Fin n := ⟨0,pos⟩
    exact ⟨j,σ j, fun p hp => hs p hp j⟩
  · intro h
    apply (rank_iff_no_cancelled D N).mpr
    rintro ⟨A,B,size,pos,cards,dis,eq⟩
    obtain ⟨x,y,ρ,hx,hy,hp⟩ := lift_matching D A.card A B rfl cards.symm eq
    obtain ⟨j,k,common⟩ := h A.card pos size ρ
    rw [← hx, ← hy] at dis
    have e : x j = y k := common (x,y) hp
    exact Multiset.disjoint_left.mp dis (mem_bag_label x j) (e.symm ▸ mem_bag_label y k)
#print axioms rank_iff_forced_pair

/-- For any list in which every two different rows jointly separate points,
    a cancelled collision needs at least eight occurrences of each sign. -/
theorem cancelled_mass_lower (D : Forms)
    (ind : ∀ i j, i ≠ j → ∀ x y, D i x = D i y → D j x = D j y → x = y)
    {A B : Multiset Plane} (coll : CancelledCollision D A B) : 8 ≤ A.card := by
  obtain ⟨pos,cards,dis,eq⟩ := coll
  obtain ⟨x,y,ρ,hx,hy,hp⟩ := lift_matching D A.card A B rfl cards.symm eq
  rw [← hx, ← hy] at dis
  let k : Fin A.card := ⟨0,pos⟩
  have h (i : Fin 8) : D i (x k) = D i (y (ρ i k)) :=
    sub_eq_zero.mp (congrFun (congrFun (LinearMap.mem_ker.mp hp) i) k)
  have inj : Function.Injective (fun i => ρ i k) := by
    intro i j he
    by_contra ne
    have e : x k = y (ρ i k) := ind i j ne _ _ (h i) (by rw [show ρ i k = ρ j k from he]; exact h j)
    exact Multiset.disjoint_left.mp dis (mem_bag_label x k)
      (e.symm ▸ mem_bag_label y (ρ i k))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
#print axioms cancelled_mass_lower

end Eight24
