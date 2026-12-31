import Fixed26
import Radix29

/- This module has no Fano imports. Its premise quantifies over every
   normalized matching of every size from 8 to 29. -/
noncomputable section
namespace Eight29
open Eight24 Eight25 Eight26 EightD24

def fixed : Eight24.Forms := proposed 29

theorem integerSchedule : fixed = Eight25.rows 51 29 := rfl

theorem firstThree : fixed 0 = evalRow 1 0 ∧ fixed 1 = evalRow 0 1 ∧
    fixed 2 = evalRow 1 1 := ⟨rfl, rfl, rfl⟩

theorem remainingFive (j : Fin 5) :
    fixed ⟨j.val + 3, by omega⟩ =
    evalRow 1 (((2 : ℝ) ^ (51 : ℕ)) ^ ((29 : ℕ) ^ j.val)) := by
  let i : Fin 8 := ⟨j.val + 3, by omega⟩
  have h0 : i.val ≠ 0 := by dsimp [i]; omega
  have h1 : i.val ≠ 1 := by dsimp [i]; omega
  have h2 : i.val ≠ 2 := by dsimp [i]; omega
  have h3 : i.val - 3 = j.val := by dsimp [i]; omega
  change fixed i = _
  rw [integerSchedule, rows, if_neg h1, slope, if_neg h0, if_neg h2, h3, pow_mul]

theorem distinct : Eight25.Distinct fixed := Eight26.schedule 29 (by decide)

theorem small : Eight24.SeparatesThrough fixed 7 :=
  (Eight24.rank_iff_through fixed 7).mp (Eight26.short 29 (by decide))

/-- The final size alone, always on the same list. -/
def Layer : Prop :=
  ∀ ρ : Eight24.Match 29, Eight25.Core ρ →
    ∃ j k : Fin 29, ∀ p ∈ LinearMap.ker (Eight24.obs fixed ρ), p.1 j = p.2 k

theorem splitTest : Eight25.ReducedTest fixed 29 ↔
    Eight25.ReducedTest fixed 28 ∧ Layer := by
  constructor
  · intro h
    exact ⟨fun n lo hi => h n lo (by omega), h 29 (by decide) (by decide)⟩
  · rintro ⟨prefixTest, lastTest⟩ n lo hi
    by_cases h : n = 29
    · subst n
      exact lastTest
    · exact prefixTest n lo (by omega)

theorem rankEquivalent : Eight24.RankTest fixed 29 ↔ Eight25.ReducedTest fixed 29 :=
  Eight26.rank_core 29 (by decide)

theorem throughEquivalent :
    Eight25.ReducedTest fixed 29 ↔ Eight24.SeparatesThrough fixed 29 :=
  Eight26.core_iff 29 (by decide)

theorem upperIf (h : Eight25.ReducedTest fixed 29) :
    Eight24.SeparatesThrough fixed 29 := throughEquivalent.mp h

theorem exactSizeIf (h : Eight25.ReducedTest fixed 29) (n : ℕ) (hn : n ≤ 29) :
    Sufficient 8 n := Eight26.upper 29 (by decide) h hn

/-- A size-28 result on a different witness is not a premise of this theorem. -/
theorem sameListSplit : Eight24.SeparatesThrough fixed 29 ↔
    Eight24.SeparatesThrough fixed 28 ∧ Layer := by
  rw [← throughEquivalent, splitTest]
  have h28 : Eight25.ReducedTest fixed 28 ↔ Eight24.SeparatesThrough fixed 28 :=
    (rank_iff_reduced fixed distinct 28).symm.trans (rank_iff_through fixed 28)
  exact and_congr_left' h28

#print Eight25.Core
#print Eight25.ReducedTest
#print Eight24.SeparatesThrough
#print Eight29.fixed
#print Eight29.Layer
#check integerSchedule
#check remainingFive
#check throughEquivalent
#check sameListSplit
#check upperIf
#print axioms integerSchedule
#print axioms firstThree
#print axioms remainingFive
#print axioms distinct
#print axioms small
#print axioms splitTest
#print axioms rankEquivalent
#print axioms throughEquivalent
#print axioms upperIf
#print axioms exactSizeIf
#print axioms sameListSplit
end Eight29
