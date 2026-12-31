import Gate29
import Review28

/- The 29-point application uses the project adapter Review28.fromPublic
   and the F8 Rev12 sources. No rank-test premise is asserted. -/
noncomputable section
namespace Eight29
open EightD24

theorem sevenFailure (n : ℕ) (hn : 15 ≤ n) : AllFail 7 n :=
  pad Review28.fromPublic hn

theorem thirty : AllFail 8 30 := doubling Review28.fromPublic

theorem beyond (n : ℕ) (hn : 30 ≤ n) : AllFail 8 n :=
  pad thirty hn

theorem notSufficient (n : ℕ) (hn : 30 ≤ n) : ¬ Sufficient 8 n :=
  obstruction (beyond n hn)

theorem notThrough30 (D : Eight24.Forms) :
    ¬ Eight24.SeparatesThrough D 30 := by
  intro yes
  apply notSufficient 30 (by decide)
  exact ⟨D, fun A B ha hb eq => yes A B ha.le hb.le eq⟩

theorem rejected30 : ¬ Eight25.ReducedTest fixed 30 := by
  intro h
  apply notThrough30 fixed
  exact (Eight24.rank_iff_through fixed 30).mp
    ((Eight25.rank_iff_reduced fixed distinct 30).mpr h)

theorem intervalIf (h : Eight25.ReducedTest fixed 29)
    (n : ℕ) (lo : 15 ≤ n) (hi : n ≤ 29) : LeastRows 8 n :=
  Eight26.interval 29 (by decide) h Review28.fromPublic lo hi

theorem sufficientIff (h : Eight25.ReducedTest fixed 29) (n : ℕ) :
    Sufficient 8 n ↔ n ≤ 29 := by
  constructor
  · intro works
    by_contra bad
    exact notSufficient n (by omega) works
  · exact exactSizeIf h n

theorem allFailIff (h : Eight25.ReducedTest fixed 29) (n : ℕ) :
    AllFail 8 n ↔ 30 ≤ n := by
  constructor
  · intro fails
    by_contra bad
    exact obstruction fails (exactSizeIf h n (by omega))
  · exact beyond n

theorem fixedIff (h : Eight25.ReducedTest fixed 29) (n : ℕ) :
    Eight24.SeparatesThrough fixed n ↔ n ≤ 29 := by
  constructor
  · intro sep
    by_contra bad
    apply notThrough30 fixed
    exact fun A B ha hb eq => sep A B (by omega) (by omega) eq
  · exact fun hn A B ha hb eq => upperIf h A B (ha.trans hn) (hb.trans hn) eq

#print EightD24.F8
#print EightD24.AllFail
#print EightD24.Sufficient
#print EightD24.LeastRows
#check Review28.fromPublic
#check thirty
#check notThrough30
#check rejected30
#check intervalIf
#check sufficientIff
#check allFailIff
#check fixedIff
#print axioms Review28.fromPublic
#print axioms sevenFailure
#print axioms thirty
#print axioms beyond
#print axioms notSufficient
#print axioms notThrough30
#print axioms rejected30
#print axioms intervalIf
#print axioms sufficientIff
#print axioms allFailIff
#print axioms fixedIff
end Eight29
