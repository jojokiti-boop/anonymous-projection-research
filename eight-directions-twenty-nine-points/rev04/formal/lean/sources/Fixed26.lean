import Final

noncomputable section
namespace Eight26
open Eight24 Eight25 EightD24

def proposed (N : ℕ) := rows (2*N-7) N

theorem schedule (N : ℕ) (lo : 26 ≤ N) : Distinct (proposed N) :=
  rows_distinct (by omega) (by omega)

theorem short (N : ℕ) (lo : 26 ≤ N) : RankTest (proposed N) 7 :=
  rank_seven (proposed N) (schedule N lo)

theorem rank_core (N : ℕ) (lo : 26 ≤ N) :
    RankTest (proposed N) N ↔ ReducedTest (proposed N) N :=
  rank_iff_reduced _ (schedule N lo) _

theorem core_iff (N : ℕ) (lo : 26 ≤ N) :
    ReducedTest (proposed N) N ↔ Eight24.SeparatesThrough (proposed N) N :=
  (rank_core N lo).symm.trans (rank_iff_through _ _)

theorem upper (N : ℕ) (lo : 26 ≤ N) (h : ReducedTest (proposed N) N)
    {n : ℕ} (hn : n ≤ N) : Sufficient 8 n := by
  refine ⟨proposed N, fun A B ha hb e => ?_⟩
  exact (core_iff N lo).mp h A B (ha.le.trans hn) (hb.le.trans hn) e

theorem interval (N : ℕ) (lo : 26 ≤ N) (h : ReducedTest (proposed N) N) (hf : F8)
    {n : ℕ} (ha : 15 ≤ n) (hb : n ≤ N) : LeastRows 8 n :=
  ⟨upper N lo h hb, fun _ hk => seven_or_fewer hf ha (by omega)⟩

theorem ceiling (N : ℕ) (hn : 30 ≤ N) (hf : F8) :
    ¬ ReducedTest (proposed N) N := by
  intro h
  exact eight_or_fewer hf hn (le_refl 8) (upper N (by omega) h (le_refl _))

theorem names :
    proposed 26 = rows 45 26 ∧ proposed 27 = rows 47 27 ∧
    proposed 28 = rows 49 28 ∧ proposed 29 = rows 51 29 := ⟨rfl,rfl,rfl,rfl⟩

#print axioms schedule
#print axioms short
#print axioms rank_core
#print axioms core_iff
#print axioms upper
#print axioms interval
#print axioms ceiling
#print axioms names
end Eight26
