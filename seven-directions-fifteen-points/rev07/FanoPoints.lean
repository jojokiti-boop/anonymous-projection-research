import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Seven scalar rows in the plane admit two different multisets of fifteen points.
The finite incidence data were generated in Python. No enumeration or generation
claim is needed to verify the theorem. Lean checks each equality and strict
inequality over all increasing tuples of real slopes.
-/
namespace Fano
noncomputable section
set_option maxHeartbeats 3000000

abbrev Slopes := Fin 7 → ℝ
abbrev Pt := ℝ × ℝ

def observe (t : ℝ) (p : Pt) := p.1 + t * p.2

-- 0 012 034 056 135 146 236 245
def p00 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 2*s 4*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 4*s 5 + s 0*s 1*s 3*s 6,
   s 0*s 1*s 2 + s 0*s 3*s 4 + s 0*s 5*s 6 + s 1*s 3*s 5 + s 1*s 4*s 6 + s 2*s 3*s 6 + s 2*s 4*s 5)

-- 1 012 035 046 136 145 234 256
def p01 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 4*s 6 + s 1*s 2*s 3*s 5 + s 0*s 2*s 4*s 5 + s 0*s 2*s 3*s 6 + s 0*s 1*s 5*s 6 + s 0*s 1*s 3*s 4,
   s 0*s 1*s 2 + s 0*s 3*s 5 + s 0*s 4*s 6 + s 1*s 3*s 6 + s 1*s 4*s 5 + s 2*s 3*s 4 + s 2*s 5*s 6)

-- 2 012 036 045 134 156 235 246
def p02 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 4*s 5 + s 1*s 2*s 3*s 6 + s 0*s 2*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 4*s 6 + s 0*s 1*s 3*s 5,
   s 0*s 1*s 2 + s 0*s 3*s 6 + s 0*s 4*s 5 + s 1*s 3*s 4 + s 1*s 5*s 6 + s 2*s 3*s 5 + s 2*s 4*s 6)

-- 3 013 024 056 126 145 235 346
def p03 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 3*s 4*s 5 + s 0*s 2*s 3*s 6 + s 0*s 1*s 4*s 6 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 3 + s 0*s 2*s 4 + s 0*s 5*s 6 + s 1*s 2*s 6 + s 1*s 4*s 5 + s 2*s 3*s 5 + s 3*s 4*s 6)

-- 4 013 025 046 124 156 236 345
def p04 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 4*s 6 + s 1*s 2*s 3*s 5 + s 0*s 3*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 4*s 5 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 3 + s 0*s 2*s 5 + s 0*s 4*s 6 + s 1*s 2*s 4 + s 1*s 5*s 6 + s 2*s 3*s 6 + s 3*s 4*s 5)

-- 5 013 026 045 125 146 234 356
def p05 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 3*s 6 + s 0*s 3*s 4*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 5*s 6 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 3 + s 0*s 2*s 6 + s 0*s 4*s 5 + s 1*s 2*s 5 + s 1*s 4*s 6 + s 2*s 3*s 4 + s 3*s 5*s 6)

-- 6 014 023 056 125 136 246 345
def p06 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 3*s 4*s 6 + s 0*s 2*s 4*s 5 + s 0*s 1*s 3*s 5 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 4 + s 0*s 2*s 3 + s 0*s 5*s 6 + s 1*s 2*s 5 + s 1*s 3*s 6 + s 2*s 4*s 6 + s 3*s 4*s 5)

-- 7 014 025 036 126 135 234 456
def p07 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 3*s 4*s 6 + s 1*s 2*s 4*s 5 + s 0*s 3*s 4*s 5 + s 0*s 2*s 4*s 6 + s 0*s 1*s 5*s 6 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 4 + s 0*s 2*s 5 + s 0*s 3*s 6 + s 1*s 2*s 6 + s 1*s 3*s 5 + s 2*s 3*s 4 + s 4*s 5*s 6)

-- 8 014 026 035 123 156 245 346
def p08 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 4*s 6 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 3*s 6 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 4 + s 0*s 2*s 6 + s 0*s 3*s 5 + s 1*s 2*s 3 + s 1*s 5*s 6 + s 2*s 4*s 5 + s 3*s 4*s 6)

-- 9 015 023 046 126 134 245 356
def p09 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 5 + s 0*s 3*s 4*s 5 + s 0*s 2*s 5*s 6 + s 0*s 1*s 3*s 6 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 5 + s 0*s 2*s 3 + s 0*s 4*s 6 + s 1*s 2*s 6 + s 1*s 3*s 4 + s 2*s 4*s 5 + s 3*s 5*s 6)

-- 10 015 024 036 123 146 256 345
def p10 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 3*s 5*s 6 + s 1*s 2*s 4*s 5 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 3*s 4 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 5 + s 0*s 2*s 4 + s 0*s 3*s 6 + s 1*s 2*s 3 + s 1*s 4*s 6 + s 2*s 5*s 6 + s 3*s 4*s 5)

-- 11 015 026 034 124 136 235 456
def p11 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 5*s 6 + s 0*s 3*s 5*s 6 + s 0*s 2*s 4*s 5 + s 0*s 1*s 4*s 6 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 5 + s 0*s 2*s 6 + s 0*s 3*s 4 + s 1*s 2*s 4 + s 1*s 3*s 6 + s 2*s 3*s 5 + s 4*s 5*s 6)

-- 12 016 023 045 124 135 256 346
def p12 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 6 + s 0*s 3*s 5*s 6 + s 0*s 2*s 4*s 6 + s 0*s 1*s 3*s 4 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 6 + s 0*s 2*s 3 + s 0*s 4*s 5 + s 1*s 2*s 4 + s 1*s 3*s 5 + s 2*s 5*s 6 + s 3*s 4*s 6)

-- 13 016 024 035 125 134 236 456
def p13 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 3*s 5*s 6 + s 1*s 2*s 4*s 6 + s 0*s 3*s 4*s 6 + s 0*s 2*s 5*s 6 + s 0*s 1*s 4*s 5 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 6 + s 0*s 2*s 4 + s 0*s 3*s 5 + s 1*s 2*s 5 + s 1*s 3*s 4 + s 2*s 3*s 6 + s 4*s 5*s 6)

-- 14 016 025 034 123 145 246 356
def p14 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 3*s 4*s 6 + s 1*s 2*s 5*s 6 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 6 + s 0*s 1*s 3*s 5 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 6 + s 0*s 2*s 5 + s 0*s 3*s 4 + s 1*s 2*s 3 + s 1*s 4*s 5 + s 2*s 4*s 6 + s 3*s 5*s 6)

-- 15 012 034 056 136 145 235 246
def p15 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 2*s 4*s 5 + s 0*s 2*s 3*s 6 + s 0*s 1*s 4*s 6 + s 0*s 1*s 3*s 5,
   s 0*s 1*s 2 + s 0*s 3*s 4 + s 0*s 5*s 6 + s 1*s 3*s 6 + s 1*s 4*s 5 + s 2*s 3*s 5 + s 2*s 4*s 6)

-- 16 012 035 046 134 156 236 245
def p16 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 4*s 6 + s 1*s 2*s 3*s 5 + s 0*s 2*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 4*s 5 + s 0*s 1*s 3*s 6,
   s 0*s 1*s 2 + s 0*s 3*s 5 + s 0*s 4*s 6 + s 1*s 3*s 4 + s 1*s 5*s 6 + s 2*s 3*s 6 + s 2*s 4*s 5)

-- 17 012 036 045 135 146 234 256
def p17 (s : Slopes) : Pt :=
  (s 3*s 4*s 5*s 6 + s 1*s 2*s 4*s 5 + s 1*s 2*s 3*s 6 + s 0*s 2*s 4*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 5*s 6 + s 0*s 1*s 3*s 4,
   s 0*s 1*s 2 + s 0*s 3*s 6 + s 0*s 4*s 5 + s 1*s 3*s 5 + s 1*s 4*s 6 + s 2*s 3*s 4 + s 2*s 5*s 6)

-- 18 013 024 056 125 146 236 345
def p18 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 3*s 4*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 4*s 5 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 3 + s 0*s 2*s 4 + s 0*s 5*s 6 + s 1*s 2*s 5 + s 1*s 4*s 6 + s 2*s 3*s 6 + s 3*s 4*s 5)

-- 19 013 025 046 126 145 234 356
def p19 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 4*s 6 + s 1*s 2*s 3*s 5 + s 0*s 3*s 4*s 5 + s 0*s 2*s 3*s 6 + s 0*s 1*s 5*s 6 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 3 + s 0*s 2*s 5 + s 0*s 4*s 6 + s 1*s 2*s 6 + s 1*s 4*s 5 + s 2*s 3*s 4 + s 3*s 5*s 6)

-- 20 013 026 045 124 156 235 346
def p20 (s : Slopes) : Pt :=
  (s 2*s 4*s 5*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 3*s 6 + s 0*s 3*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 4*s 6 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 3 + s 0*s 2*s 6 + s 0*s 4*s 5 + s 1*s 2*s 4 + s 1*s 5*s 6 + s 2*s 3*s 5 + s 3*s 4*s 6)

-- 21 014 023 056 126 135 245 346
def p21 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 4 + s 0*s 3*s 4*s 5 + s 0*s 2*s 4*s 6 + s 0*s 1*s 3*s 6 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 4 + s 0*s 2*s 3 + s 0*s 5*s 6 + s 1*s 2*s 6 + s 1*s 3*s 5 + s 2*s 4*s 5 + s 3*s 4*s 6)

-- 22 014 025 036 123 156 246 345
def p22 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 3*s 4*s 6 + s 1*s 2*s 4*s 5 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 4 + s 0*s 1*s 3*s 5 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 4 + s 0*s 2*s 5 + s 0*s 3*s 6 + s 1*s 2*s 3 + s 1*s 5*s 6 + s 2*s 4*s 6 + s 3*s 4*s 5)

-- 23 014 026 035 125 136 234 456
def p23 (s : Slopes) : Pt :=
  (s 2*s 3*s 5*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 4*s 6 + s 0*s 3*s 4*s 6 + s 0*s 2*s 4*s 5 + s 0*s 1*s 5*s 6 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 4 + s 0*s 2*s 6 + s 0*s 3*s 5 + s 1*s 2*s 5 + s 1*s 3*s 6 + s 2*s 3*s 4 + s 4*s 5*s 6)

-- 24 015 023 046 124 136 256 345
def p24 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 5 + s 0*s 3*s 5*s 6 + s 0*s 2*s 4*s 5 + s 0*s 1*s 3*s 4 + s 0*s 1*s 2*s 6,
   s 0*s 1*s 5 + s 0*s 2*s 3 + s 0*s 4*s 6 + s 1*s 2*s 4 + s 1*s 3*s 6 + s 2*s 5*s 6 + s 3*s 4*s 5)

-- 25 015 024 036 126 134 235 456
def p25 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 3*s 5*s 6 + s 1*s 2*s 4*s 5 + s 0*s 3*s 4*s 5 + s 0*s 2*s 5*s 6 + s 0*s 1*s 4*s 6 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 5 + s 0*s 2*s 4 + s 0*s 3*s 6 + s 1*s 2*s 6 + s 1*s 3*s 4 + s 2*s 3*s 5 + s 4*s 5*s 6)

-- 26 015 026 034 123 146 245 356
def p26 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 6 + s 1*s 3*s 4*s 5 + s 1*s 2*s 5*s 6 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 5 + s 0*s 1*s 3*s 6 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 5 + s 0*s 2*s 6 + s 0*s 3*s 4 + s 1*s 2*s 3 + s 1*s 4*s 6 + s 2*s 4*s 5 + s 3*s 5*s 6)

-- 27 016 023 045 125 134 246 356
def p27 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 4*s 5*s 6 + s 1*s 2*s 3*s 6 + s 0*s 3*s 4*s 6 + s 0*s 2*s 5*s 6 + s 0*s 1*s 3*s 5 + s 0*s 1*s 2*s 4,
   s 0*s 1*s 6 + s 0*s 2*s 3 + s 0*s 4*s 5 + s 1*s 2*s 5 + s 1*s 3*s 4 + s 2*s 4*s 6 + s 3*s 5*s 6)

-- 28 016 024 035 123 145 256 346
def p28 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 3*s 5*s 6 + s 1*s 2*s 4*s 6 + s 0*s 4*s 5*s 6 + s 0*s 2*s 3*s 6 + s 0*s 1*s 3*s 4 + s 0*s 1*s 2*s 5,
   s 0*s 1*s 6 + s 0*s 2*s 4 + s 0*s 3*s 5 + s 1*s 2*s 3 + s 1*s 4*s 5 + s 2*s 5*s 6 + s 3*s 4*s 6)

-- 29 016 025 034 124 135 236 456
def p29 (s : Slopes) : Pt :=
  (s 2*s 3*s 4*s 5 + s 1*s 3*s 4*s 6 + s 1*s 2*s 5*s 6 + s 0*s 3*s 5*s 6 + s 0*s 2*s 4*s 6 + s 0*s 1*s 4*s 5 + s 0*s 1*s 2*s 3,
   s 0*s 1*s 6 + s 0*s 2*s 5 + s 0*s 3*s 4 + s 1*s 2*s 4 + s 1*s 3*s 5 + s 2*s 3*s 6 + s 4*s 5*s 6)

def left (s : Slopes) : Multiset Pt :=
  ({p00 s} : Multiset Pt) +
  ({p01 s} : Multiset Pt) +
  ({p02 s} : Multiset Pt) +
  ({p03 s} : Multiset Pt) +
  ({p04 s} : Multiset Pt) +
  ({p05 s} : Multiset Pt) +
  ({p06 s} : Multiset Pt) +
  ({p07 s} : Multiset Pt) +
  ({p08 s} : Multiset Pt) +
  ({p09 s} : Multiset Pt) +
  ({p10 s} : Multiset Pt) +
  ({p11 s} : Multiset Pt) +
  ({p12 s} : Multiset Pt) +
  ({p13 s} : Multiset Pt) +
  ({p14 s} : Multiset Pt)

theorem left_size (s : Slopes) : (left s).card = 15 := by simp [left]
def right (s : Slopes) : Multiset Pt :=
  ({p15 s} : Multiset Pt) +
  ({p16 s} : Multiset Pt) +
  ({p17 s} : Multiset Pt) +
  ({p18 s} : Multiset Pt) +
  ({p19 s} : Multiset Pt) +
  ({p20 s} : Multiset Pt) +
  ({p21 s} : Multiset Pt) +
  ({p22 s} : Multiset Pt) +
  ({p23 s} : Multiset Pt) +
  ({p24 s} : Multiset Pt) +
  ({p25 s} : Multiset Pt) +
  ({p26 s} : Multiset Pt) +
  ({p27 s} : Multiset Pt) +
  ({p28 s} : Multiset Pt) +
  ({p29 s} : Multiset Pt)

theorem right_size (s : Slopes) : (right s).card = 15 := by simp [right]
end
end Fano
