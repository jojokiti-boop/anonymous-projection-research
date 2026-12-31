import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Prod

/-!
One more row by translation. The input is an explicit premise about sets.
All rows are arbitrary real linear forms on the plane, possibly zero.
Projected values keep multiplicity, even when distinct points coalesce.
-/

noncomputable section
namespace EightD24

abbrev Point := ℝ × ℝ
abbrev Row := Point →ₗ[ℝ] ℝ

def hist (d : Row) (A : Finset Point) : Multiset ℝ := A.val.map d

/-- A collision for *each* prescribed list, with ordinary sets on both sides. -/
def AllFail (m n : ℕ) : Prop :=
  ∀ D : Fin m → Row, ∃ A B : Finset Point,
    A.card = n ∧ B.card = n ∧ A ≠ B ∧ ∀ i, hist (D i) A = hist (D i) B

/-- Precisely the size-fifteen implication needed from Rev12, as a proposition. -/
def F8 : Prop := AllFail 7 15

private theorem kernel_point (d : Row) : ∃ v : Point, v ≠ 0 ∧ d v = 0 := by
  by_cases ha : d (1, 0) = 0
  · exact ⟨(1, 0), by simp, ha⟩
  let a := d (1, 0)
  let b := d (0, 1)
  refine ⟨b • ((1, 0) : Point) - a • ((0, 1) : Point), ?_, ?_⟩
  · intro e
    have he := congrArg Prod.snd e
    simp [a, ha] at he
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm b a)

private def shift (h : Point) : Point ↪ Point := ⟨(· + h), add_left_injective h⟩

/-- Choose the translate on an infinite kernel line outside the difference set. -/
private theorem avoid (d : Row) (P : Finset Point) :
    ∃ h : Point, d h = 0 ∧ Disjoint P (P.map (shift h)) := by
  classical
  obtain ⟨v, hv, hd⟩ := kernel_point d
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have inf := Set.infinite_range_of_injective (smul_left_injective ℝ hv)
  obtain ⟨h, ⟨t, rfl⟩, hsep⟩ := inf.exists_notMem_finset
    ((P ×ˢ P).image (fun z => z.1 - z.2))
  refine ⟨t • v, by rw [map_smul, hd, smul_zero], Finset.disjoint_left.mpr ?_⟩
  intro x hx hmem
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hmem
  exact hsep (Finset.mem_image.mpr ⟨(y + t • v, y), Finset.mem_product.mpr ⟨hx, hy⟩,
    add_sub_cancel_left y (t • v)⟩)

private theorem histogram (d : Row) (A B : Finset Point) (h : Point)
    (hd : Disjoint A (B.map (shift h))) :
    hist d (A.disjUnion (B.map (shift h)) hd) =
    hist d A + (hist d B).map (fun x => x + d h) := by
  change Multiset.map d (A.val + B.val.map (shift h)) =
    A.val.map d + (B.val.map d).map (fun x => x + d h)
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  simp [shift, map_add]

/-- General doubling, without a disjointness assumption on the input pair. -/
theorem double_one {m n : ℕ} (hf : AllFail m n) : AllFail (m + 1) (n + n) := by
  classical
  intro D
  obtain ⟨A, B, ha, hb, hne, heq⟩ := hf (fun i => D i.castSucc)
  let P := A ∪ B
  have hA : A ⊆ P := Finset.subset_union_left
  have hB : B ⊆ P := Finset.subset_union_right
  obtain ⟨h, hlast, hsep⟩ := avoid (D (Fin.last m)) P
  have hma : A.map (shift h) ⊆ P.map (shift h) := Finset.map_subset_map.mpr hA
  have hmb : B.map (shift h) ⊆ P.map (shift h) := Finset.map_subset_map.mpr hB
  have hab : Disjoint A (B.map (shift h)) := Disjoint.mono hA hmb hsep
  have hba : Disjoint B (A.map (shift h)) := Disjoint.mono hB hma hsep
  let X := A.disjUnion (B.map (shift h)) hab
  let Y := B.disjUnion (A.map (shift h)) hba
  refine ⟨X, Y, by simp only [X, Finset.card_disjUnion, Finset.card_map, ha, hb],
    by simp only [Y, Finset.card_disjUnion, Finset.card_map, ha, hb], ?_, ?_⟩
  · intro e
    apply hne
    ext x
    by_cases hx : x ∈ P
    · have hnot := Finset.disjoint_left.mp hsep hx
      have hnA : x ∉ A.map (shift h) := fun hh => hnot (hma hh)
      have hnB : x ∉ B.map (shift h) := fun hh => hnot (hmb hh)
      simpa [X, Y, hnA, hnB] using Finset.ext_iff.mp e x
    · exact iff_of_false (fun hh => hx (hA hh)) (fun hh => hx (hB hh))
  · intro i
    refine Fin.lastCases (motive := fun j => hist (D j) X = hist (D j) Y) ?_ ?_ i
    · dsimp [X, Y]
      rw [histogram, histogram, hlast]
      simp [add_comm]
    · intro j
      dsimp [X, Y]
      rw [histogram, histogram, heq j]

/-- Conditional theorem. F8 itself is not asserted or imported. -/
theorem doubling (hf : F8) : AllFail 8 30 := double_one (m := 7) (n := 15) hf


/-- Extend both ordinary sets by the same fresh points. -/
theorem pad {m a n : ℕ} (hf : AllFail m a) (han : a ≤ n) : AllFail m n := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun t : ℕ => (t : ℝ)) Nat.cast_injective
  letI : Infinite Point := Infinite.of_injective (fun t : ℝ => ((t, 0) : Point))
    (fun _ _ e => congrArg Prod.fst e)
  induction n, han using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    intro D
    obtain ⟨A, B, ha, hb, hne, heq⟩ := ih D
    obtain ⟨x, hx⟩ := (A ∪ B).exists_notMem
    have hA : x ∉ A := fun hxA => hx (Finset.mem_union.mpr (Or.inl hxA))
    have hB : x ∉ B := fun hxB => hx (Finset.mem_union.mpr (Or.inr hxB))
    refine ⟨A.cons x hA, B.cons x hB, by rw [Finset.card_cons, ha],
      by rw [Finset.card_cons, hb], ?_, ?_⟩
    · intro e
      have h := congrArg Finset.val e
      rw [Finset.cons_val, Finset.cons_val, Multiset.cons_inj_right] at h
      exact hne (Finset.val_injective h)
    · intro i
      unfold hist
      rw [Finset.cons_val, Finset.cons_val, Multiset.map_cons, Multiset.map_cons]
      exact (Multiset.cons_inj_right _).mpr (heq i)

/-- Append arbitrary rows to a shorter list before invoking failure. -/
theorem fewer_rows {k m n : ℕ} (hf : AllFail m n) (hkm : k ≤ m) : AllFail k n := by
  intro D
  let E : Fin m → Row := fun i => if hi : i.val < k then D ⟨i.val, hi⟩ else 0
  obtain ⟨A, B, ha, hb, hne, heq⟩ := hf E
  refine ⟨A, B, ha, hb, hne, fun i => ?_⟩
  simpa [E, i.isLt] using heq (i.castLE hkm)

/-- Simultaneous recovery on all multisets of size at most N by a fixed list. -/
def SeparatesThrough (D : Fin 8 → ((ℝ × ℝ) →ₗ[ℝ] ℝ)) (N : ℕ) : Prop :=
  ∀ A B : Multiset (ℝ × ℝ), A.card ≤ N → B.card ≤ N →
  (∀ i, A.map (D i) = B.map (D i)) → A = B

/-- Existence of a good list on multisets of exactly n points. -/
def Sufficient (m n : ℕ) : Prop :=
  ∃ D : Fin m → Row, ∀ A B : Multiset Point, A.card = n → B.card = n →
    (∀ i, A.map (D i) = B.map (D i)) → A = B

/-- The claim that the least sufficient list length at size n is m. -/
def LeastRows (m n : ℕ) : Prop := Sufficient m n ∧ ∀ k < m, ¬ Sufficient k n

theorem obstruction {m n : ℕ} (hf : AllFail m n) : ¬ Sufficient m n := by
  rintro ⟨D, hD⟩
  obtain ⟨A, B, ha, hb, hne, heq⟩ := hf D
  exact hne (Finset.val_injective (hD A.val B.val ha hb heq))

theorem seven_or_fewer {n k : ℕ} (hf : F8) (hn : 15 ≤ n) (hk : k ≤ 7) :
    ¬ Sufficient k n := obstruction (fewer_rows (pad hf hn) hk)

theorem eight_or_fewer {n k : ℕ} (hf : F8) (hn : 30 ≤ n) (hk : k ≤ 8) :
    ¬ Sufficient k n := obstruction (fewer_rows (pad (doubling hf) hn) hk)

/-- The good-list premise is separate from F8. -/
theorem upper {n : ℕ} (h24 : ∃ D, SeparatesThrough D 24) (hn : n ≤ 24) :
    Sufficient 8 n := by
  obtain ⟨D, hD⟩ := h24
  refine ⟨D, fun A B ha hb h => hD A B (ha.le.trans hn) (hb.le.trans hn) h⟩

/-- Conditional determination of the least number of rows on the interval. -/
theorem exact_interval (hf : F8) (h24 : ∃ D, SeparatesThrough D 24)
    {n : ℕ} (hlo : 15 ≤ n) (hhi : n ≤ 24) : LeastRows 8 n :=
  ⟨upper h24 hhi, fun _ hk => seven_or_fewer hf hlo (Nat.le_of_lt_succ hk)⟩

#print axioms EightD24.double_one
#print axioms EightD24.doubling
#print axioms EightD24.pad
#print axioms EightD24.fewer_rows
#print axioms EightD24.obstruction
#print axioms EightD24.seven_or_fewer
#print axioms EightD24.eight_or_fewer
#print axioms EightD24.upper
#print axioms EightD24.exact_interval

end EightD24

