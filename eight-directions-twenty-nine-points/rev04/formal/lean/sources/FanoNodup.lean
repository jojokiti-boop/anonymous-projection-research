import Arbitrary
import Mathlib.Data.Multiset.UnionInter
namespace Fano
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem factor_ne (s : Slopes) (h : StrictMono s) (r a b c d e f g j : Fin 7) (P Q : Pt)
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f) (gj : g ≠ j)
    (H : observe (s r) P - observe (s r) Q =
      (s a-s b)*(s c-s d)*(s e-s f)*(s g-s j)) : P ≠ Q := by
  have D (u v : Fin 7) (hne : u ≠ v) : s u - s v ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (h.injective he))
  intro E
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (D a b ab) (D c d cd)) (D e f ef)) (D g j gj))
  rw [← H, E, sub_self]

theorem d00_01 (s : Slopes) (h : StrictMono s) : p00 s ≠ p01 s := by
  apply factor_ne s h 0 3 6 4 5 0 1 0 2 (p00 s) (p01 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p01
  dsimp only
  ring

theorem d00_02 (s : Slopes) (h : StrictMono s) : p00 s ≠ p02 s := by
  apply factor_ne s h 0 3 5 4 6 0 1 0 2 (p00 s) (p02 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p02
  dsimp only
  ring

theorem d00_03 (s : Slopes) (h : StrictMono s) : p00 s ≠ p03 s := by
  apply factor_ne s h 0 1 4 2 3 0 5 0 6 (p00 s) (p03 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p03
  dsimp only
  ring

theorem d00_04 (s : Slopes) (h : StrictMono s) : p00 s ≠ p04 s := by
  apply factor_ne s h 2 1 5 2 3 2 6 0 4 (p00 s) (p04 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p04
  dsimp only
  ring

theorem d00_05 (s : Slopes) (h : StrictMono s) : p00 s ≠ p05 s := by
  apply factor_ne s h 1 1 4 1 6 2 3 0 5 (p00 s) (p05 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p05
  dsimp only
  ring

theorem d00_06 (s : Slopes) (h : StrictMono s) : p00 s ≠ p06 s := by
  apply factor_ne s h 0 1 3 2 4 0 5 0 6 (p00 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p06
  dsimp only
  ring

theorem d00_07 (s : Slopes) (h : StrictMono s) : p00 s ≠ p07 s := by
  apply factor_ne s h 1 1 3 1 5 2 4 0 6 (p00 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p07
  dsimp only
  ring

theorem d00_08 (s : Slopes) (h : StrictMono s) : p00 s ≠ p08 s := by
  apply factor_ne s h 2 1 6 2 4 2 5 0 3 (p00 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p08
  dsimp only
  ring

theorem d00_09 (s : Slopes) (h : StrictMono s) : p00 s ≠ p09 s := by
  apply factor_ne s h 2 1 3 2 4 2 5 0 6 (p00 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p09
  dsimp only
  ring

theorem d00_10 (s : Slopes) (h : StrictMono s) : p00 s ≠ p10 s := by
  apply factor_ne s h 1 1 4 1 6 2 5 0 3 (p00 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p10
  dsimp only
  ring

theorem d00_11 (s : Slopes) (h : StrictMono s) : p00 s ≠ p11 s := by
  apply factor_ne s h 0 1 6 2 5 0 3 0 4 (p00 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p11
  dsimp only
  ring

theorem d00_12 (s : Slopes) (h : StrictMono s) : p00 s ≠ p12 s := by
  apply factor_ne s h 1 1 3 1 5 2 6 0 4 (p00 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p12
  dsimp only
  ring

theorem d00_13 (s : Slopes) (h : StrictMono s) : p00 s ≠ p13 s := by
  apply factor_ne s h 2 1 4 2 3 2 6 0 5 (p00 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p13
  dsimp only
  ring

theorem d00_14 (s : Slopes) (h : StrictMono s) : p00 s ≠ p14 s := by
  apply factor_ne s h 0 1 5 2 6 0 3 0 4 (p00 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p00 p14
  dsimp only
  ring

theorem d01_02 (s : Slopes) (h : StrictMono s) : p01 s ≠ p02 s := by
  apply factor_ne s h 0 3 4 5 6 0 1 0 2 (p01 s) (p02 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p02
  dsimp only
  ring

theorem d01_03 (s : Slopes) (h : StrictMono s) : p01 s ≠ p03 s := by
  apply factor_ne s h 1 1 4 1 5 2 3 0 6 (p01 s) (p03 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p03
  dsimp only
  ring

theorem d01_04 (s : Slopes) (h : StrictMono s) : p01 s ≠ p04 s := by
  apply factor_ne s h 0 1 5 2 3 0 4 0 6 (p01 s) (p04 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p04
  dsimp only
  ring

theorem d01_05 (s : Slopes) (h : StrictMono s) : p01 s ≠ p05 s := by
  apply factor_ne s h 2 1 6 2 3 2 4 0 5 (p01 s) (p05 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p05
  dsimp only
  ring

theorem d01_06 (s : Slopes) (h : StrictMono s) : p01 s ≠ p06 s := by
  apply factor_ne s h 1 1 3 1 6 2 4 0 5 (p01 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p06
  dsimp only
  ring

theorem d01_07 (s : Slopes) (h : StrictMono s) : p01 s ≠ p07 s := by
  apply factor_ne s h 2 1 5 2 3 2 4 0 6 (p01 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p07
  dsimp only
  ring

theorem d01_08 (s : Slopes) (h : StrictMono s) : p01 s ≠ p08 s := by
  apply factor_ne s h 0 1 6 2 4 0 3 0 5 (p01 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p08
  dsimp only
  ring

theorem d01_09 (s : Slopes) (h : StrictMono s) : p01 s ≠ p09 s := by
  apply factor_ne s h 0 1 3 2 5 0 4 0 6 (p01 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p09
  dsimp only
  ring

theorem d01_10 (s : Slopes) (h : StrictMono s) : p01 s ≠ p10 s := by
  apply factor_ne s h 2 1 4 2 5 2 6 0 3 (p01 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p10
  dsimp only
  ring

theorem d01_11 (s : Slopes) (h : StrictMono s) : p01 s ≠ p11 s := by
  apply factor_ne s h 1 1 3 1 6 2 5 0 4 (p01 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p11
  dsimp only
  ring

theorem d01_12 (s : Slopes) (h : StrictMono s) : p01 s ≠ p12 s := by
  apply factor_ne s h 2 1 3 2 5 2 6 0 4 (p01 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p12
  dsimp only
  ring

theorem d01_13 (s : Slopes) (h : StrictMono s) : p01 s ≠ p13 s := by
  apply factor_ne s h 0 1 4 2 6 0 3 0 5 (p01 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p13
  dsimp only
  ring

theorem d01_14 (s : Slopes) (h : StrictMono s) : p01 s ≠ p14 s := by
  apply factor_ne s h 1 1 4 1 5 2 6 0 3 (p01 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p01 p14
  dsimp only
  ring

theorem d02_03 (s : Slopes) (h : StrictMono s) : p02 s ≠ p03 s := by
  apply factor_ne s h 2 1 4 2 3 2 5 0 6 (p02 s) (p03 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p03
  dsimp only
  ring

theorem d02_04 (s : Slopes) (h : StrictMono s) : p02 s ≠ p04 s := by
  apply factor_ne s h 1 1 5 1 6 2 3 0 4 (p02 s) (p04 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p04
  dsimp only
  ring

theorem d02_05 (s : Slopes) (h : StrictMono s) : p02 s ≠ p05 s := by
  apply factor_ne s h 0 1 6 2 3 0 4 0 5 (p02 s) (p05 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p05
  dsimp only
  ring

theorem d02_06 (s : Slopes) (h : StrictMono s) : p02 s ≠ p06 s := by
  apply factor_ne s h 2 1 3 2 4 2 6 0 5 (p02 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p06
  dsimp only
  ring

theorem d02_07 (s : Slopes) (h : StrictMono s) : p02 s ≠ p07 s := by
  apply factor_ne s h 0 1 5 2 4 0 3 0 6 (p02 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p07
  dsimp only
  ring

theorem d02_08 (s : Slopes) (h : StrictMono s) : p02 s ≠ p08 s := by
  apply factor_ne s h 1 1 5 1 6 2 4 0 3 (p02 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p08
  dsimp only
  ring

theorem d02_09 (s : Slopes) (h : StrictMono s) : p02 s ≠ p09 s := by
  apply factor_ne s h 1 1 3 1 4 2 5 0 6 (p02 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p09
  dsimp only
  ring

theorem d02_10 (s : Slopes) (h : StrictMono s) : p02 s ≠ p10 s := by
  apply factor_ne s h 0 1 4 2 5 0 3 0 6 (p02 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p10
  dsimp only
  ring

theorem d02_11 (s : Slopes) (h : StrictMono s) : p02 s ≠ p11 s := by
  apply factor_ne s h 2 1 6 2 3 2 5 0 4 (p02 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p11
  dsimp only
  ring

theorem d02_12 (s : Slopes) (h : StrictMono s) : p02 s ≠ p12 s := by
  apply factor_ne s h 0 1 3 2 6 0 4 0 5 (p02 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p12
  dsimp only
  ring

theorem d02_13 (s : Slopes) (h : StrictMono s) : p02 s ≠ p13 s := by
  apply factor_ne s h 1 1 3 1 4 2 6 0 5 (p02 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p13
  dsimp only
  ring

theorem d02_14 (s : Slopes) (h : StrictMono s) : p02 s ≠ p14 s := by
  apply factor_ne s h 2 1 5 2 4 2 6 0 3 (p02 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p02 p14
  dsimp only
  ring

theorem d03_04 (s : Slopes) (h : StrictMono s) : p03 s ≠ p04 s := by
  apply factor_ne s h 0 2 6 4 5 0 1 0 3 (p03 s) (p04 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p04
  dsimp only
  ring

theorem d03_05 (s : Slopes) (h : StrictMono s) : p03 s ≠ p05 s := by
  apply factor_ne s h 0 2 5 4 6 0 1 0 3 (p03 s) (p05 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p05
  dsimp only
  ring

theorem d03_06 (s : Slopes) (h : StrictMono s) : p03 s ≠ p06 s := by
  apply factor_ne s h 0 1 2 3 4 0 5 0 6 (p03 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p06
  dsimp only
  ring

theorem d03_07 (s : Slopes) (h : StrictMono s) : p03 s ≠ p07 s := by
  apply factor_ne s h 1 1 2 1 6 3 4 0 5 (p03 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p07
  dsimp only
  ring

theorem d03_08 (s : Slopes) (h : StrictMono s) : p03 s ≠ p08 s := by
  apply factor_ne s h 3 1 5 3 4 3 6 0 2 (p03 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p08
  dsimp only
  ring

theorem d03_09 (s : Slopes) (h : StrictMono s) : p03 s ≠ p09 s := by
  apply factor_ne s h 1 1 2 1 6 3 5 0 4 (p03 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p09
  dsimp only
  ring

theorem d03_10 (s : Slopes) (h : StrictMono s) : p03 s ≠ p10 s := by
  apply factor_ne s h 0 1 6 3 5 0 2 0 4 (p03 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p10
  dsimp only
  ring

theorem d03_11 (s : Slopes) (h : StrictMono s) : p03 s ≠ p11 s := by
  apply factor_ne s h 2 2 3 2 5 4 6 0 1 (p03 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p11
  dsimp only
  ring

theorem d03_12 (s : Slopes) (h : StrictMono s) : p03 s ≠ p12 s := by
  apply factor_ne s h 3 1 2 3 4 3 6 0 5 (p03 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p12
  dsimp only
  ring

theorem d03_13 (s : Slopes) (h : StrictMono s) : p03 s ≠ p13 s := by
  apply factor_ne s h 0 1 5 3 6 0 2 0 4 (p03 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p13
  dsimp only
  ring

theorem d03_14 (s : Slopes) (h : StrictMono s) : p03 s ≠ p14 s := by
  apply factor_ne s h 1 1 4 1 5 3 6 0 2 (p03 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p03 p14
  dsimp only
  ring

theorem d04_05 (s : Slopes) (h : StrictMono s) : p04 s ≠ p05 s := by
  apply factor_ne s h 0 2 4 5 6 0 1 0 3 (p04 s) (p05 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p05
  dsimp only
  ring

theorem d04_06 (s : Slopes) (h : StrictMono s) : p04 s ≠ p06 s := by
  apply factor_ne s h 3 1 2 3 4 3 5 0 6 (p04 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p06
  dsimp only
  ring

theorem d04_07 (s : Slopes) (h : StrictMono s) : p04 s ≠ p07 s := by
  apply factor_ne s h 0 1 6 3 4 0 2 0 5 (p04 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p07
  dsimp only
  ring

theorem d04_08 (s : Slopes) (h : StrictMono s) : p04 s ≠ p08 s := by
  apply factor_ne s h 1 1 5 1 6 3 4 0 2 (p04 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p08
  dsimp only
  ring

theorem d04_09 (s : Slopes) (h : StrictMono s) : p04 s ≠ p09 s := by
  apply factor_ne s h 0 1 2 3 5 0 4 0 6 (p04 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p09
  dsimp only
  ring

theorem d04_10 (s : Slopes) (h : StrictMono s) : p04 s ≠ p10 s := by
  apply factor_ne s h 3 1 6 3 4 3 5 0 2 (p04 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p10
  dsimp only
  ring

theorem d04_11 (s : Slopes) (h : StrictMono s) : p04 s ≠ p11 s := by
  apply factor_ne s h 1 1 2 1 4 3 5 0 6 (p04 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p11
  dsimp only
  ring

theorem d04_12 (s : Slopes) (h : StrictMono s) : p04 s ≠ p12 s := by
  apply factor_ne s h 1 1 2 1 4 3 6 0 5 (p04 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p12
  dsimp only
  ring

theorem d04_13 (s : Slopes) (h : StrictMono s) : p04 s ≠ p13 s := by
  apply factor_ne s h 2 3 2 2 6 4 5 0 1 (p04 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p13
  dsimp only
  ring

theorem d04_14 (s : Slopes) (h : StrictMono s) : p04 s ≠ p14 s := by
  apply factor_ne s h 0 1 4 3 6 0 2 0 5 (p04 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p04 p14
  dsimp only
  ring

theorem d05_06 (s : Slopes) (h : StrictMono s) : p05 s ≠ p06 s := by
  apply factor_ne s h 1 1 2 1 5 3 4 0 6 (p05 s) (p06 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p06
  dsimp only
  ring

theorem d05_07 (s : Slopes) (h : StrictMono s) : p05 s ≠ p07 s := by
  apply factor_ne s h 2 3 2 2 4 5 6 0 1 (p05 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p07
  dsimp only
  ring

theorem d05_08 (s : Slopes) (h : StrictMono s) : p05 s ≠ p08 s := by
  apply factor_ne s h 0 1 5 3 4 0 2 0 6 (p05 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p08
  dsimp only
  ring

theorem d05_09 (s : Slopes) (h : StrictMono s) : p05 s ≠ p09 s := by
  apply factor_ne s h 3 1 2 3 5 3 6 0 4 (p05 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p09
  dsimp only
  ring

theorem d05_10 (s : Slopes) (h : StrictMono s) : p05 s ≠ p10 s := by
  apply factor_ne s h 1 1 4 1 6 3 5 0 2 (p05 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p10
  dsimp only
  ring

theorem d05_11 (s : Slopes) (h : StrictMono s) : p05 s ≠ p11 s := by
  apply factor_ne s h 0 1 4 3 5 0 2 0 6 (p05 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p11
  dsimp only
  ring

theorem d05_12 (s : Slopes) (h : StrictMono s) : p05 s ≠ p12 s := by
  apply factor_ne s h 0 1 2 3 6 0 4 0 5 (p05 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p12
  dsimp only
  ring

theorem d05_13 (s : Slopes) (h : StrictMono s) : p05 s ≠ p13 s := by
  apply factor_ne s h 1 1 2 1 5 3 6 0 4 (p05 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p13
  dsimp only
  ring

theorem d05_14 (s : Slopes) (h : StrictMono s) : p05 s ≠ p14 s := by
  apply factor_ne s h 3 1 4 3 5 3 6 0 2 (p05 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p05 p14
  dsimp only
  ring

theorem d06_07 (s : Slopes) (h : StrictMono s) : p06 s ≠ p07 s := by
  apply factor_ne s h 0 2 6 3 5 0 1 0 4 (p06 s) (p07 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p07
  dsimp only
  ring

theorem d06_08 (s : Slopes) (h : StrictMono s) : p06 s ≠ p08 s := by
  apply factor_ne s h 0 2 5 3 6 0 1 0 4 (p06 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p08
  dsimp only
  ring

theorem d06_09 (s : Slopes) (h : StrictMono s) : p06 s ≠ p09 s := by
  apply factor_ne s h 0 1 6 4 5 0 2 0 3 (p06 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p09
  dsimp only
  ring

theorem d06_10 (s : Slopes) (h : StrictMono s) : p06 s ≠ p10 s := by
  apply factor_ne s h 3 2 6 3 4 3 5 0 1 (p06 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p10
  dsimp only
  ring

theorem d06_11 (s : Slopes) (h : StrictMono s) : p06 s ≠ p11 s := by
  apply factor_ne s h 1 1 3 1 6 4 5 0 2 (p06 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p11
  dsimp only
  ring

theorem d06_12 (s : Slopes) (h : StrictMono s) : p06 s ≠ p12 s := by
  apply factor_ne s h 0 1 5 4 6 0 2 0 3 (p06 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p12
  dsimp only
  ring

theorem d06_13 (s : Slopes) (h : StrictMono s) : p06 s ≠ p13 s := by
  apply factor_ne s h 1 1 2 1 5 4 6 0 3 (p06 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p13
  dsimp only
  ring

theorem d06_14 (s : Slopes) (h : StrictMono s) : p06 s ≠ p14 s := by
  apply factor_ne s h 2 2 4 2 6 3 5 0 1 (p06 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p06 p14
  dsimp only
  ring

theorem d07_08 (s : Slopes) (h : StrictMono s) : p07 s ≠ p08 s := by
  apply factor_ne s h 0 2 3 5 6 0 1 0 4 (p07 s) (p08 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p08
  dsimp only
  ring

theorem d07_09 (s : Slopes) (h : StrictMono s) : p07 s ≠ p09 s := by
  apply factor_ne s h 1 1 2 1 6 4 5 0 3 (p07 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p09
  dsimp only
  ring

theorem d07_10 (s : Slopes) (h : StrictMono s) : p07 s ≠ p10 s := by
  apply factor_ne s h 0 1 2 4 5 0 3 0 6 (p07 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p10
  dsimp only
  ring

theorem d07_11 (s : Slopes) (h : StrictMono s) : p07 s ≠ p11 s := by
  apply factor_ne s h 4 1 3 4 5 4 6 0 2 (p07 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p11
  dsimp only
  ring

theorem d07_12 (s : Slopes) (h : StrictMono s) : p07 s ≠ p12 s := by
  apply factor_ne s h 1 1 3 1 5 4 6 0 2 (p07 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p12
  dsimp only
  ring

theorem d07_13 (s : Slopes) (h : StrictMono s) : p07 s ≠ p13 s := by
  apply factor_ne s h 4 1 2 4 5 4 6 0 3 (p07 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p13
  dsimp only
  ring

theorem d07_14 (s : Slopes) (h : StrictMono s) : p07 s ≠ p14 s := by
  apply factor_ne s h 0 1 3 4 6 0 2 0 5 (p07 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p07 p14
  dsimp only
  ring

theorem d08_09 (s : Slopes) (h : StrictMono s) : p08 s ≠ p09 s := by
  apply factor_ne s h 2 4 2 2 5 3 6 0 1 (p08 s) (p09 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p09
  dsimp only
  ring

theorem d08_10 (s : Slopes) (h : StrictMono s) : p08 s ≠ p10 s := by
  apply factor_ne s h 1 1 2 1 3 4 5 0 6 (p08 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p10
  dsimp only
  ring

theorem d08_11 (s : Slopes) (h : StrictMono s) : p08 s ≠ p11 s := by
  apply factor_ne s h 0 1 3 4 5 0 2 0 6 (p08 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p11
  dsimp only
  ring

theorem d08_12 (s : Slopes) (h : StrictMono s) : p08 s ≠ p12 s := by
  apply factor_ne s h 3 5 2 3 4 3 6 0 1 (p08 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p12
  dsimp only
  ring

theorem d08_13 (s : Slopes) (h : StrictMono s) : p08 s ≠ p13 s := by
  apply factor_ne s h 0 1 2 4 6 0 3 0 5 (p08 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p13
  dsimp only
  ring

theorem d08_14 (s : Slopes) (h : StrictMono s) : p08 s ≠ p14 s := by
  apply factor_ne s h 1 1 2 1 3 4 6 0 5 (p08 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p08 p14
  dsimp only
  ring

theorem d09_10 (s : Slopes) (h : StrictMono s) : p09 s ≠ p10 s := by
  apply factor_ne s h 0 2 6 3 4 0 1 0 5 (p09 s) (p10 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p09 p10
  dsimp only
  ring

theorem d09_11 (s : Slopes) (h : StrictMono s) : p09 s ≠ p11 s := by
  apply factor_ne s h 0 2 4 3 6 0 1 0 5 (p09 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p09 p11
  dsimp only
  ring

theorem d09_12 (s : Slopes) (h : StrictMono s) : p09 s ≠ p12 s := by
  apply factor_ne s h 0 1 4 5 6 0 2 0 3 (p09 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p09 p12
  dsimp only
  ring

theorem d09_13 (s : Slopes) (h : StrictMono s) : p09 s ≠ p13 s := by
  apply factor_ne s h 1 1 3 1 4 5 6 0 2 (p09 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p09 p13
  dsimp only
  ring

theorem d09_14 (s : Slopes) (h : StrictMono s) : p09 s ≠ p14 s := by
  apply factor_ne s h 3 2 4 3 5 3 6 0 1 (p09 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p09 p14
  dsimp only
  ring

theorem d10_11 (s : Slopes) (h : StrictMono s) : p10 s ≠ p11 s := by
  apply factor_ne s h 0 2 3 4 6 0 1 0 5 (p10 s) (p11 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p10 p11
  dsimp only
  ring

theorem d10_12 (s : Slopes) (h : StrictMono s) : p10 s ≠ p12 s := by
  apply factor_ne s h 2 5 2 2 6 3 4 0 1 (p10 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p10 p12
  dsimp only
  ring

theorem d10_13 (s : Slopes) (h : StrictMono s) : p10 s ≠ p13 s := by
  apply factor_ne s h 0 1 3 5 6 0 2 0 4 (p10 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p10 p13
  dsimp only
  ring

theorem d10_14 (s : Slopes) (h : StrictMono s) : p10 s ≠ p14 s := by
  apply factor_ne s h 1 1 2 1 3 5 6 0 4 (p10 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p10 p14
  dsimp only
  ring

theorem d11_12 (s : Slopes) (h : StrictMono s) : p11 s ≠ p12 s := by
  apply factor_ne s h 1 1 2 1 4 5 6 0 3 (p11 s) (p12 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p11 p12
  dsimp only
  ring

theorem d11_13 (s : Slopes) (h : StrictMono s) : p11 s ≠ p13 s := by
  apply factor_ne s h 4 3 2 4 5 4 6 0 1 (p11 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p11 p13
  dsimp only
  ring

theorem d11_14 (s : Slopes) (h : StrictMono s) : p11 s ≠ p14 s := by
  apply factor_ne s h 0 1 2 5 6 0 3 0 4 (p11 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p11 p14
  dsimp only
  ring

theorem d12_13 (s : Slopes) (h : StrictMono s) : p12 s ≠ p13 s := by
  apply factor_ne s h 0 2 5 3 4 0 1 0 6 (p12 s) (p13 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p12 p13
  dsimp only
  ring

theorem d12_14 (s : Slopes) (h : StrictMono s) : p12 s ≠ p14 s := by
  apply factor_ne s h 0 2 4 3 5 0 1 0 6 (p12 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p12 p14
  dsimp only
  ring

theorem d13_14 (s : Slopes) (h : StrictMono s) : p13 s ≠ p14 s := by
  apply factor_ne s h 0 2 3 4 5 0 1 0 6 (p13 s) (p14 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p13 p14
  dsimp only
  ring

theorem d15_16 (s : Slopes) (h : StrictMono s) : p15 s ≠ p16 s := by
  apply factor_ne s h 0 3 6 4 5 0 1 0 2 (p15 s) (p16 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p16
  dsimp only
  ring

theorem d15_17 (s : Slopes) (h : StrictMono s) : p15 s ≠ p17 s := by
  apply factor_ne s h 0 3 5 4 6 0 1 0 2 (p15 s) (p17 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p17
  dsimp only
  ring

theorem d15_18 (s : Slopes) (h : StrictMono s) : p15 s ≠ p18 s := by
  apply factor_ne s h 0 1 4 2 3 0 5 0 6 (p15 s) (p18 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p18
  dsimp only
  ring

theorem d15_19 (s : Slopes) (h : StrictMono s) : p15 s ≠ p19 s := by
  apply factor_ne s h 1 1 4 1 5 2 3 0 6 (p15 s) (p19 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p19
  dsimp only
  ring

theorem d15_20 (s : Slopes) (h : StrictMono s) : p15 s ≠ p20 s := by
  apply factor_ne s h 2 1 6 2 3 2 5 0 4 (p15 s) (p20 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p20
  dsimp only
  ring

theorem d15_21 (s : Slopes) (h : StrictMono s) : p15 s ≠ p21 s := by
  apply factor_ne s h 0 1 3 2 4 0 5 0 6 (p15 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p21
  dsimp only
  ring

theorem d15_22 (s : Slopes) (h : StrictMono s) : p15 s ≠ p22 s := by
  apply factor_ne s h 2 1 5 2 4 2 6 0 3 (p15 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p22
  dsimp only
  ring

theorem d15_23 (s : Slopes) (h : StrictMono s) : p15 s ≠ p23 s := by
  apply factor_ne s h 1 1 3 1 6 2 4 0 5 (p15 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p23
  dsimp only
  ring

theorem d15_24 (s : Slopes) (h : StrictMono s) : p15 s ≠ p24 s := by
  apply factor_ne s h 1 1 3 1 6 2 5 0 4 (p15 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p24
  dsimp only
  ring

theorem d15_25 (s : Slopes) (h : StrictMono s) : p15 s ≠ p25 s := by
  apply factor_ne s h 2 1 4 2 3 2 5 0 6 (p15 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p25
  dsimp only
  ring

theorem d15_26 (s : Slopes) (h : StrictMono s) : p15 s ≠ p26 s := by
  apply factor_ne s h 0 1 6 2 5 0 3 0 4 (p15 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p26
  dsimp only
  ring

theorem d15_27 (s : Slopes) (h : StrictMono s) : p15 s ≠ p27 s := by
  apply factor_ne s h 2 1 3 2 4 2 6 0 5 (p15 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p27
  dsimp only
  ring

theorem d15_28 (s : Slopes) (h : StrictMono s) : p15 s ≠ p28 s := by
  apply factor_ne s h 1 1 4 1 5 2 6 0 3 (p15 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p28
  dsimp only
  ring

theorem d15_29 (s : Slopes) (h : StrictMono s) : p15 s ≠ p29 s := by
  apply factor_ne s h 0 1 5 2 6 0 3 0 4 (p15 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p15 p29
  dsimp only
  ring

theorem d16_17 (s : Slopes) (h : StrictMono s) : p16 s ≠ p17 s := by
  apply factor_ne s h 0 3 4 5 6 0 1 0 2 (p16 s) (p17 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p17
  dsimp only
  ring

theorem d16_18 (s : Slopes) (h : StrictMono s) : p16 s ≠ p18 s := by
  apply factor_ne s h 2 1 4 2 3 2 6 0 5 (p16 s) (p18 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p18
  dsimp only
  ring

theorem d16_19 (s : Slopes) (h : StrictMono s) : p16 s ≠ p19 s := by
  apply factor_ne s h 0 1 5 2 3 0 4 0 6 (p16 s) (p19 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p19
  dsimp only
  ring

theorem d16_20 (s : Slopes) (h : StrictMono s) : p16 s ≠ p20 s := by
  apply factor_ne s h 1 1 5 1 6 2 3 0 4 (p16 s) (p20 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p20
  dsimp only
  ring

theorem d16_21 (s : Slopes) (h : StrictMono s) : p16 s ≠ p21 s := by
  apply factor_ne s h 2 1 3 2 4 2 5 0 6 (p16 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p21
  dsimp only
  ring

theorem d16_22 (s : Slopes) (h : StrictMono s) : p16 s ≠ p22 s := by
  apply factor_ne s h 1 1 5 1 6 2 4 0 3 (p16 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p22
  dsimp only
  ring

theorem d16_23 (s : Slopes) (h : StrictMono s) : p16 s ≠ p23 s := by
  apply factor_ne s h 0 1 6 2 4 0 3 0 5 (p16 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p23
  dsimp only
  ring

theorem d16_24 (s : Slopes) (h : StrictMono s) : p16 s ≠ p24 s := by
  apply factor_ne s h 0 1 3 2 5 0 4 0 6 (p16 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p24
  dsimp only
  ring

theorem d16_25 (s : Slopes) (h : StrictMono s) : p16 s ≠ p25 s := by
  apply factor_ne s h 1 1 3 1 4 2 5 0 6 (p16 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p25
  dsimp only
  ring

theorem d16_26 (s : Slopes) (h : StrictMono s) : p16 s ≠ p26 s := by
  apply factor_ne s h 2 1 6 2 4 2 5 0 3 (p16 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p26
  dsimp only
  ring

theorem d16_27 (s : Slopes) (h : StrictMono s) : p16 s ≠ p27 s := by
  apply factor_ne s h 1 1 3 1 4 2 6 0 5 (p16 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p27
  dsimp only
  ring

theorem d16_28 (s : Slopes) (h : StrictMono s) : p16 s ≠ p28 s := by
  apply factor_ne s h 0 1 4 2 6 0 3 0 5 (p16 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p28
  dsimp only
  ring

theorem d16_29 (s : Slopes) (h : StrictMono s) : p16 s ≠ p29 s := by
  apply factor_ne s h 2 1 5 2 3 2 6 0 4 (p16 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p16 p29
  dsimp only
  ring

theorem d17_18 (s : Slopes) (h : StrictMono s) : p17 s ≠ p18 s := by
  apply factor_ne s h 1 1 4 1 6 2 3 0 5 (p17 s) (p18 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p18
  dsimp only
  ring

theorem d17_19 (s : Slopes) (h : StrictMono s) : p17 s ≠ p19 s := by
  apply factor_ne s h 2 1 5 2 3 2 4 0 6 (p17 s) (p19 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p19
  dsimp only
  ring

theorem d17_20 (s : Slopes) (h : StrictMono s) : p17 s ≠ p20 s := by
  apply factor_ne s h 0 1 6 2 3 0 4 0 5 (p17 s) (p20 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p20
  dsimp only
  ring

theorem d17_21 (s : Slopes) (h : StrictMono s) : p17 s ≠ p21 s := by
  apply factor_ne s h 1 1 3 1 5 2 4 0 6 (p17 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p21
  dsimp only
  ring

theorem d17_22 (s : Slopes) (h : StrictMono s) : p17 s ≠ p22 s := by
  apply factor_ne s h 0 1 5 2 4 0 3 0 6 (p17 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p22
  dsimp only
  ring

theorem d17_23 (s : Slopes) (h : StrictMono s) : p17 s ≠ p23 s := by
  apply factor_ne s h 2 1 6 2 3 2 4 0 5 (p17 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p23
  dsimp only
  ring

theorem d17_24 (s : Slopes) (h : StrictMono s) : p17 s ≠ p24 s := by
  apply factor_ne s h 2 1 3 2 5 2 6 0 4 (p17 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p24
  dsimp only
  ring

theorem d17_25 (s : Slopes) (h : StrictMono s) : p17 s ≠ p25 s := by
  apply factor_ne s h 0 1 4 2 5 0 3 0 6 (p17 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p25
  dsimp only
  ring

theorem d17_26 (s : Slopes) (h : StrictMono s) : p17 s ≠ p26 s := by
  apply factor_ne s h 1 1 4 1 6 2 5 0 3 (p17 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p26
  dsimp only
  ring

theorem d17_27 (s : Slopes) (h : StrictMono s) : p17 s ≠ p27 s := by
  apply factor_ne s h 0 1 3 2 6 0 4 0 5 (p17 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p27
  dsimp only
  ring

theorem d17_28 (s : Slopes) (h : StrictMono s) : p17 s ≠ p28 s := by
  apply factor_ne s h 2 1 4 2 5 2 6 0 3 (p17 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p28
  dsimp only
  ring

theorem d17_29 (s : Slopes) (h : StrictMono s) : p17 s ≠ p29 s := by
  apply factor_ne s h 1 1 3 1 5 2 6 0 4 (p17 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p17 p29
  dsimp only
  ring

theorem d18_19 (s : Slopes) (h : StrictMono s) : p18 s ≠ p19 s := by
  apply factor_ne s h 0 2 6 4 5 0 1 0 3 (p18 s) (p19 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p19
  dsimp only
  ring

theorem d18_20 (s : Slopes) (h : StrictMono s) : p18 s ≠ p20 s := by
  apply factor_ne s h 0 2 5 4 6 0 1 0 3 (p18 s) (p20 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p20
  dsimp only
  ring

theorem d18_21 (s : Slopes) (h : StrictMono s) : p18 s ≠ p21 s := by
  apply factor_ne s h 0 1 2 3 4 0 5 0 6 (p18 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p21
  dsimp only
  ring

theorem d18_22 (s : Slopes) (h : StrictMono s) : p18 s ≠ p22 s := by
  apply factor_ne s h 3 1 6 3 4 3 5 0 2 (p18 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p22
  dsimp only
  ring

theorem d18_23 (s : Slopes) (h : StrictMono s) : p18 s ≠ p23 s := by
  apply factor_ne s h 1 1 2 1 5 3 4 0 6 (p18 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p23
  dsimp only
  ring

theorem d18_24 (s : Slopes) (h : StrictMono s) : p18 s ≠ p24 s := by
  apply factor_ne s h 3 1 2 3 4 3 5 0 6 (p18 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p24
  dsimp only
  ring

theorem d18_25 (s : Slopes) (h : StrictMono s) : p18 s ≠ p25 s := by
  apply factor_ne s h 0 1 6 3 5 0 2 0 4 (p18 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p25
  dsimp only
  ring

theorem d18_26 (s : Slopes) (h : StrictMono s) : p18 s ≠ p26 s := by
  apply factor_ne s h 1 1 4 1 6 3 5 0 2 (p18 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p26
  dsimp only
  ring

theorem d18_27 (s : Slopes) (h : StrictMono s) : p18 s ≠ p27 s := by
  apply factor_ne s h 1 1 2 1 5 3 6 0 4 (p18 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p27
  dsimp only
  ring

theorem d18_28 (s : Slopes) (h : StrictMono s) : p18 s ≠ p28 s := by
  apply factor_ne s h 0 1 5 3 6 0 2 0 4 (p18 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p28
  dsimp only
  ring

theorem d18_29 (s : Slopes) (h : StrictMono s) : p18 s ≠ p29 s := by
  apply factor_ne s h 2 2 3 2 6 4 5 0 1 (p18 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p18 p29
  dsimp only
  ring

theorem d19_20 (s : Slopes) (h : StrictMono s) : p19 s ≠ p20 s := by
  apply factor_ne s h 0 2 4 5 6 0 1 0 3 (p19 s) (p20 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p20
  dsimp only
  ring

theorem d19_21 (s : Slopes) (h : StrictMono s) : p19 s ≠ p21 s := by
  apply factor_ne s h 1 1 2 1 6 3 4 0 5 (p19 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p21
  dsimp only
  ring

theorem d19_22 (s : Slopes) (h : StrictMono s) : p19 s ≠ p22 s := by
  apply factor_ne s h 0 1 6 3 4 0 2 0 5 (p19 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p22
  dsimp only
  ring

theorem d19_23 (s : Slopes) (h : StrictMono s) : p19 s ≠ p23 s := by
  apply factor_ne s h 2 2 3 2 4 5 6 0 1 (p19 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p23
  dsimp only
  ring

theorem d19_24 (s : Slopes) (h : StrictMono s) : p19 s ≠ p24 s := by
  apply factor_ne s h 0 1 2 3 5 0 4 0 6 (p19 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p24
  dsimp only
  ring

theorem d19_25 (s : Slopes) (h : StrictMono s) : p19 s ≠ p25 s := by
  apply factor_ne s h 1 1 2 1 6 3 5 0 4 (p19 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p25
  dsimp only
  ring

theorem d19_26 (s : Slopes) (h : StrictMono s) : p19 s ≠ p26 s := by
  apply factor_ne s h 3 1 4 3 5 3 6 0 2 (p19 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p26
  dsimp only
  ring

theorem d19_27 (s : Slopes) (h : StrictMono s) : p19 s ≠ p27 s := by
  apply factor_ne s h 3 1 2 3 5 3 6 0 4 (p19 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p27
  dsimp only
  ring

theorem d19_28 (s : Slopes) (h : StrictMono s) : p19 s ≠ p28 s := by
  apply factor_ne s h 1 1 4 1 5 3 6 0 2 (p19 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p28
  dsimp only
  ring

theorem d19_29 (s : Slopes) (h : StrictMono s) : p19 s ≠ p29 s := by
  apply factor_ne s h 0 1 4 3 6 0 2 0 5 (p19 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p19 p29
  dsimp only
  ring

theorem d20_21 (s : Slopes) (h : StrictMono s) : p20 s ≠ p21 s := by
  apply factor_ne s h 3 1 2 3 4 3 6 0 5 (p20 s) (p21 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p21
  dsimp only
  ring

theorem d20_22 (s : Slopes) (h : StrictMono s) : p20 s ≠ p22 s := by
  apply factor_ne s h 1 1 5 1 6 3 4 0 2 (p20 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p22
  dsimp only
  ring

theorem d20_23 (s : Slopes) (h : StrictMono s) : p20 s ≠ p23 s := by
  apply factor_ne s h 0 1 5 3 4 0 2 0 6 (p20 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p23
  dsimp only
  ring

theorem d20_24 (s : Slopes) (h : StrictMono s) : p20 s ≠ p24 s := by
  apply factor_ne s h 1 1 2 1 4 3 5 0 6 (p20 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p24
  dsimp only
  ring

theorem d20_25 (s : Slopes) (h : StrictMono s) : p20 s ≠ p25 s := by
  apply factor_ne s h 2 3 2 2 5 4 6 0 1 (p20 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p25
  dsimp only
  ring

theorem d20_26 (s : Slopes) (h : StrictMono s) : p20 s ≠ p26 s := by
  apply factor_ne s h 0 1 4 3 5 0 2 0 6 (p20 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p26
  dsimp only
  ring

theorem d20_27 (s : Slopes) (h : StrictMono s) : p20 s ≠ p27 s := by
  apply factor_ne s h 0 1 2 3 6 0 4 0 5 (p20 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p27
  dsimp only
  ring

theorem d20_28 (s : Slopes) (h : StrictMono s) : p20 s ≠ p28 s := by
  apply factor_ne s h 3 1 5 3 4 3 6 0 2 (p20 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p28
  dsimp only
  ring

theorem d20_29 (s : Slopes) (h : StrictMono s) : p20 s ≠ p29 s := by
  apply factor_ne s h 1 1 2 1 4 3 6 0 5 (p20 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p20 p29
  dsimp only
  ring

theorem d21_22 (s : Slopes) (h : StrictMono s) : p21 s ≠ p22 s := by
  apply factor_ne s h 0 2 6 3 5 0 1 0 4 (p21 s) (p22 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p22
  dsimp only
  ring

theorem d21_23 (s : Slopes) (h : StrictMono s) : p21 s ≠ p23 s := by
  apply factor_ne s h 0 2 5 3 6 0 1 0 4 (p21 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p23
  dsimp only
  ring

theorem d21_24 (s : Slopes) (h : StrictMono s) : p21 s ≠ p24 s := by
  apply factor_ne s h 0 1 6 4 5 0 2 0 3 (p21 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p24
  dsimp only
  ring

theorem d21_25 (s : Slopes) (h : StrictMono s) : p21 s ≠ p25 s := by
  apply factor_ne s h 1 1 2 1 6 4 5 0 3 (p21 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p25
  dsimp only
  ring

theorem d21_26 (s : Slopes) (h : StrictMono s) : p21 s ≠ p26 s := by
  apply factor_ne s h 2 2 4 2 5 3 6 0 1 (p21 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p26
  dsimp only
  ring

theorem d21_27 (s : Slopes) (h : StrictMono s) : p21 s ≠ p27 s := by
  apply factor_ne s h 0 1 5 4 6 0 2 0 3 (p21 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p27
  dsimp only
  ring

theorem d21_28 (s : Slopes) (h : StrictMono s) : p21 s ≠ p28 s := by
  apply factor_ne s h 3 2 5 3 4 3 6 0 1 (p21 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p28
  dsimp only
  ring

theorem d21_29 (s : Slopes) (h : StrictMono s) : p21 s ≠ p29 s := by
  apply factor_ne s h 1 1 3 1 5 4 6 0 2 (p21 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p21 p29
  dsimp only
  ring

theorem d22_23 (s : Slopes) (h : StrictMono s) : p22 s ≠ p23 s := by
  apply factor_ne s h 0 2 3 5 6 0 1 0 4 (p22 s) (p23 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p23
  dsimp only
  ring

theorem d22_24 (s : Slopes) (h : StrictMono s) : p22 s ≠ p24 s := by
  apply factor_ne s h 3 6 2 3 4 3 5 0 1 (p22 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p24
  dsimp only
  ring

theorem d22_25 (s : Slopes) (h : StrictMono s) : p22 s ≠ p25 s := by
  apply factor_ne s h 0 1 2 4 5 0 3 0 6 (p22 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p25
  dsimp only
  ring

theorem d22_26 (s : Slopes) (h : StrictMono s) : p22 s ≠ p26 s := by
  apply factor_ne s h 1 1 2 1 3 4 5 0 6 (p22 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p26
  dsimp only
  ring

theorem d22_27 (s : Slopes) (h : StrictMono s) : p22 s ≠ p27 s := by
  apply factor_ne s h 2 4 2 2 6 3 5 0 1 (p22 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p27
  dsimp only
  ring

theorem d22_28 (s : Slopes) (h : StrictMono s) : p22 s ≠ p28 s := by
  apply factor_ne s h 1 1 2 1 3 4 6 0 5 (p22 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p28
  dsimp only
  ring

theorem d22_29 (s : Slopes) (h : StrictMono s) : p22 s ≠ p29 s := by
  apply factor_ne s h 0 1 3 4 6 0 2 0 5 (p22 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p22 p29
  dsimp only
  ring

theorem d23_24 (s : Slopes) (h : StrictMono s) : p23 s ≠ p24 s := by
  apply factor_ne s h 1 1 3 1 6 4 5 0 2 (p23 s) (p24 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p24
  dsimp only
  ring

theorem d23_25 (s : Slopes) (h : StrictMono s) : p23 s ≠ p25 s := by
  apply factor_ne s h 4 1 2 4 5 4 6 0 3 (p23 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p25
  dsimp only
  ring

theorem d23_26 (s : Slopes) (h : StrictMono s) : p23 s ≠ p26 s := by
  apply factor_ne s h 0 1 3 4 5 0 2 0 6 (p23 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p26
  dsimp only
  ring

theorem d23_27 (s : Slopes) (h : StrictMono s) : p23 s ≠ p27 s := by
  apply factor_ne s h 1 1 2 1 5 4 6 0 3 (p23 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p27
  dsimp only
  ring

theorem d23_28 (s : Slopes) (h : StrictMono s) : p23 s ≠ p28 s := by
  apply factor_ne s h 0 1 2 4 6 0 3 0 5 (p23 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p28
  dsimp only
  ring

theorem d23_29 (s : Slopes) (h : StrictMono s) : p23 s ≠ p29 s := by
  apply factor_ne s h 4 1 3 4 5 4 6 0 2 (p23 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p23 p29
  dsimp only
  ring

theorem d24_25 (s : Slopes) (h : StrictMono s) : p24 s ≠ p25 s := by
  apply factor_ne s h 0 2 6 3 4 0 1 0 5 (p24 s) (p25 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p24 p25
  dsimp only
  ring

theorem d24_26 (s : Slopes) (h : StrictMono s) : p24 s ≠ p26 s := by
  apply factor_ne s h 0 2 4 3 6 0 1 0 5 (p24 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p24 p26
  dsimp only
  ring

theorem d24_27 (s : Slopes) (h : StrictMono s) : p24 s ≠ p27 s := by
  apply factor_ne s h 0 1 4 5 6 0 2 0 3 (p24 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p24 p27
  dsimp only
  ring

theorem d24_28 (s : Slopes) (h : StrictMono s) : p24 s ≠ p28 s := by
  apply factor_ne s h 2 2 5 2 6 3 4 0 1 (p24 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p24 p28
  dsimp only
  ring

theorem d24_29 (s : Slopes) (h : StrictMono s) : p24 s ≠ p29 s := by
  apply factor_ne s h 1 1 2 1 4 5 6 0 3 (p24 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p24 p29
  dsimp only
  ring

theorem d25_26 (s : Slopes) (h : StrictMono s) : p25 s ≠ p26 s := by
  apply factor_ne s h 0 2 3 4 6 0 1 0 5 (p25 s) (p26 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p25 p26
  dsimp only
  ring

theorem d25_27 (s : Slopes) (h : StrictMono s) : p25 s ≠ p27 s := by
  apply factor_ne s h 1 1 3 1 4 5 6 0 2 (p25 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p25 p27
  dsimp only
  ring

theorem d25_28 (s : Slopes) (h : StrictMono s) : p25 s ≠ p28 s := by
  apply factor_ne s h 0 1 3 5 6 0 2 0 4 (p25 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p25 p28
  dsimp only
  ring

theorem d25_29 (s : Slopes) (h : StrictMono s) : p25 s ≠ p29 s := by
  apply factor_ne s h 4 2 3 4 5 4 6 0 1 (p25 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p25 p29
  dsimp only
  ring

theorem d26_27 (s : Slopes) (h : StrictMono s) : p26 s ≠ p27 s := by
  apply factor_ne s h 3 4 2 3 5 3 6 0 1 (p26 s) (p27 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p26 p27
  dsimp only
  ring

theorem d26_28 (s : Slopes) (h : StrictMono s) : p26 s ≠ p28 s := by
  apply factor_ne s h 1 1 2 1 3 5 6 0 4 (p26 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p26 p28
  dsimp only
  ring

theorem d26_29 (s : Slopes) (h : StrictMono s) : p26 s ≠ p29 s := by
  apply factor_ne s h 0 1 2 5 6 0 3 0 4 (p26 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p26 p29
  dsimp only
  ring

theorem d27_28 (s : Slopes) (h : StrictMono s) : p27 s ≠ p28 s := by
  apply factor_ne s h 0 2 5 3 4 0 1 0 6 (p27 s) (p28 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p27 p28
  dsimp only
  ring

theorem d27_29 (s : Slopes) (h : StrictMono s) : p27 s ≠ p29 s := by
  apply factor_ne s h 0 2 4 3 5 0 1 0 6 (p27 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p27 p29
  dsimp only
  ring

theorem d28_29 (s : Slopes) (h : StrictMono s) : p28 s ≠ p29 s := by
  apply factor_ne s h 0 2 3 4 5 0 1 0 6 (p28 s) (p29 s) (by decide) (by decide) (by decide) (by decide)
  unfold observe p28 p29
  dsimp only
  ring

theorem left_nodup (s : Slopes) (h : StrictMono s) : (left s).Nodup := by
  classical
  simp [left, Multiset.nodup_add, Multiset.disjoint_add_left, Multiset.disjoint_add_right, Multiset.disjoint_singleton, Multiset.singleton_disjoint, Multiset.mem_singleton,
    d00_01 s h,
    d00_02 s h,
    d00_03 s h,
    d00_04 s h,
    d00_05 s h,
    d00_06 s h,
    d00_07 s h,
    d00_08 s h,
    d00_09 s h,
    d00_10 s h,
    d00_11 s h,
    d00_12 s h,
    d00_13 s h,
    d00_14 s h,
    d01_02 s h,
    d01_03 s h,
    d01_04 s h,
    d01_05 s h,
    d01_06 s h,
    d01_07 s h,
    d01_08 s h,
    d01_09 s h,
    d01_10 s h,
    d01_11 s h,
    d01_12 s h,
    d01_13 s h,
    d01_14 s h,
    d02_03 s h,
    d02_04 s h,
    d02_05 s h,
    d02_06 s h,
    d02_07 s h,
    d02_08 s h,
    d02_09 s h,
    d02_10 s h,
    d02_11 s h,
    d02_12 s h,
    d02_13 s h,
    d02_14 s h,
    d03_04 s h,
    d03_05 s h,
    d03_06 s h,
    d03_07 s h,
    d03_08 s h,
    d03_09 s h,
    d03_10 s h,
    d03_11 s h,
    d03_12 s h,
    d03_13 s h,
    d03_14 s h,
    d04_05 s h,
    d04_06 s h,
    d04_07 s h,
    d04_08 s h,
    d04_09 s h,
    d04_10 s h,
    d04_11 s h,
    d04_12 s h,
    d04_13 s h,
    d04_14 s h,
    d05_06 s h,
    d05_07 s h,
    d05_08 s h,
    d05_09 s h,
    d05_10 s h,
    d05_11 s h,
    d05_12 s h,
    d05_13 s h,
    d05_14 s h,
    d06_07 s h,
    d06_08 s h,
    d06_09 s h,
    d06_10 s h,
    d06_11 s h,
    d06_12 s h,
    d06_13 s h,
    d06_14 s h,
    d07_08 s h,
    d07_09 s h,
    d07_10 s h,
    d07_11 s h,
    d07_12 s h,
    d07_13 s h,
    d07_14 s h,
    d08_09 s h,
    d08_10 s h,
    d08_11 s h,
    d08_12 s h,
    d08_13 s h,
    d08_14 s h,
    d09_10 s h,
    d09_11 s h,
    d09_12 s h,
    d09_13 s h,
    d09_14 s h,
    d10_11 s h,
    d10_12 s h,
    d10_13 s h,
    d10_14 s h,
    d11_12 s h,
    d11_13 s h,
    d11_14 s h,
    d12_13 s h,
    d12_14 s h,
    d13_14 s h,
    (d00_01 s h).symm,
    (d00_02 s h).symm,
    (d00_03 s h).symm,
    (d00_04 s h).symm,
    (d00_05 s h).symm,
    (d00_06 s h).symm,
    (d00_07 s h).symm,
    (d00_08 s h).symm,
    (d00_09 s h).symm,
    (d00_10 s h).symm,
    (d00_11 s h).symm,
    (d00_12 s h).symm,
    (d00_13 s h).symm,
    (d00_14 s h).symm,
    (d01_02 s h).symm,
    (d01_03 s h).symm,
    (d01_04 s h).symm,
    (d01_05 s h).symm,
    (d01_06 s h).symm,
    (d01_07 s h).symm,
    (d01_08 s h).symm,
    (d01_09 s h).symm,
    (d01_10 s h).symm,
    (d01_11 s h).symm,
    (d01_12 s h).symm,
    (d01_13 s h).symm,
    (d01_14 s h).symm,
    (d02_03 s h).symm,
    (d02_04 s h).symm,
    (d02_05 s h).symm,
    (d02_06 s h).symm,
    (d02_07 s h).symm,
    (d02_08 s h).symm,
    (d02_09 s h).symm,
    (d02_10 s h).symm,
    (d02_11 s h).symm,
    (d02_12 s h).symm,
    (d02_13 s h).symm,
    (d02_14 s h).symm,
    (d03_04 s h).symm,
    (d03_05 s h).symm,
    (d03_06 s h).symm,
    (d03_07 s h).symm,
    (d03_08 s h).symm,
    (d03_09 s h).symm,
    (d03_10 s h).symm,
    (d03_11 s h).symm,
    (d03_12 s h).symm,
    (d03_13 s h).symm,
    (d03_14 s h).symm,
    (d04_05 s h).symm,
    (d04_06 s h).symm,
    (d04_07 s h).symm,
    (d04_08 s h).symm,
    (d04_09 s h).symm,
    (d04_10 s h).symm,
    (d04_11 s h).symm,
    (d04_12 s h).symm,
    (d04_13 s h).symm,
    (d04_14 s h).symm,
    (d05_06 s h).symm,
    (d05_07 s h).symm,
    (d05_08 s h).symm,
    (d05_09 s h).symm,
    (d05_10 s h).symm,
    (d05_11 s h).symm,
    (d05_12 s h).symm,
    (d05_13 s h).symm,
    (d05_14 s h).symm,
    (d06_07 s h).symm,
    (d06_08 s h).symm,
    (d06_09 s h).symm,
    (d06_10 s h).symm,
    (d06_11 s h).symm,
    (d06_12 s h).symm,
    (d06_13 s h).symm,
    (d06_14 s h).symm,
    (d07_08 s h).symm,
    (d07_09 s h).symm,
    (d07_10 s h).symm,
    (d07_11 s h).symm,
    (d07_12 s h).symm,
    (d07_13 s h).symm,
    (d07_14 s h).symm,
    (d08_09 s h).symm,
    (d08_10 s h).symm,
    (d08_11 s h).symm,
    (d08_12 s h).symm,
    (d08_13 s h).symm,
    (d08_14 s h).symm,
    (d09_10 s h).symm,
    (d09_11 s h).symm,
    (d09_12 s h).symm,
    (d09_13 s h).symm,
    (d09_14 s h).symm,
    (d10_11 s h).symm,
    (d10_12 s h).symm,
    (d10_13 s h).symm,
    (d10_14 s h).symm,
    (d11_12 s h).symm,
    (d11_13 s h).symm,
    (d11_14 s h).symm,
    (d12_13 s h).symm,
    (d12_14 s h).symm,
    (d13_14 s h).symm]
theorem right_nodup (s : Slopes) (h : StrictMono s) : (right s).Nodup := by
  classical
  simp [right, Multiset.nodup_add, Multiset.disjoint_add_left, Multiset.disjoint_add_right, Multiset.disjoint_singleton, Multiset.singleton_disjoint, Multiset.mem_singleton,
    d15_16 s h,
    d15_17 s h,
    d15_18 s h,
    d15_19 s h,
    d15_20 s h,
    d15_21 s h,
    d15_22 s h,
    d15_23 s h,
    d15_24 s h,
    d15_25 s h,
    d15_26 s h,
    d15_27 s h,
    d15_28 s h,
    d15_29 s h,
    d16_17 s h,
    d16_18 s h,
    d16_19 s h,
    d16_20 s h,
    d16_21 s h,
    d16_22 s h,
    d16_23 s h,
    d16_24 s h,
    d16_25 s h,
    d16_26 s h,
    d16_27 s h,
    d16_28 s h,
    d16_29 s h,
    d17_18 s h,
    d17_19 s h,
    d17_20 s h,
    d17_21 s h,
    d17_22 s h,
    d17_23 s h,
    d17_24 s h,
    d17_25 s h,
    d17_26 s h,
    d17_27 s h,
    d17_28 s h,
    d17_29 s h,
    d18_19 s h,
    d18_20 s h,
    d18_21 s h,
    d18_22 s h,
    d18_23 s h,
    d18_24 s h,
    d18_25 s h,
    d18_26 s h,
    d18_27 s h,
    d18_28 s h,
    d18_29 s h,
    d19_20 s h,
    d19_21 s h,
    d19_22 s h,
    d19_23 s h,
    d19_24 s h,
    d19_25 s h,
    d19_26 s h,
    d19_27 s h,
    d19_28 s h,
    d19_29 s h,
    d20_21 s h,
    d20_22 s h,
    d20_23 s h,
    d20_24 s h,
    d20_25 s h,
    d20_26 s h,
    d20_27 s h,
    d20_28 s h,
    d20_29 s h,
    d21_22 s h,
    d21_23 s h,
    d21_24 s h,
    d21_25 s h,
    d21_26 s h,
    d21_27 s h,
    d21_28 s h,
    d21_29 s h,
    d22_23 s h,
    d22_24 s h,
    d22_25 s h,
    d22_26 s h,
    d22_27 s h,
    d22_28 s h,
    d22_29 s h,
    d23_24 s h,
    d23_25 s h,
    d23_26 s h,
    d23_27 s h,
    d23_28 s h,
    d23_29 s h,
    d24_25 s h,
    d24_26 s h,
    d24_27 s h,
    d24_28 s h,
    d24_29 s h,
    d25_26 s h,
    d25_27 s h,
    d25_28 s h,
    d25_29 s h,
    d26_27 s h,
    d26_28 s h,
    d26_29 s h,
    d27_28 s h,
    d27_29 s h,
    d28_29 s h,
    (d15_16 s h).symm,
    (d15_17 s h).symm,
    (d15_18 s h).symm,
    (d15_19 s h).symm,
    (d15_20 s h).symm,
    (d15_21 s h).symm,
    (d15_22 s h).symm,
    (d15_23 s h).symm,
    (d15_24 s h).symm,
    (d15_25 s h).symm,
    (d15_26 s h).symm,
    (d15_27 s h).symm,
    (d15_28 s h).symm,
    (d15_29 s h).symm,
    (d16_17 s h).symm,
    (d16_18 s h).symm,
    (d16_19 s h).symm,
    (d16_20 s h).symm,
    (d16_21 s h).symm,
    (d16_22 s h).symm,
    (d16_23 s h).symm,
    (d16_24 s h).symm,
    (d16_25 s h).symm,
    (d16_26 s h).symm,
    (d16_27 s h).symm,
    (d16_28 s h).symm,
    (d16_29 s h).symm,
    (d17_18 s h).symm,
    (d17_19 s h).symm,
    (d17_20 s h).symm,
    (d17_21 s h).symm,
    (d17_22 s h).symm,
    (d17_23 s h).symm,
    (d17_24 s h).symm,
    (d17_25 s h).symm,
    (d17_26 s h).symm,
    (d17_27 s h).symm,
    (d17_28 s h).symm,
    (d17_29 s h).symm,
    (d18_19 s h).symm,
    (d18_20 s h).symm,
    (d18_21 s h).symm,
    (d18_22 s h).symm,
    (d18_23 s h).symm,
    (d18_24 s h).symm,
    (d18_25 s h).symm,
    (d18_26 s h).symm,
    (d18_27 s h).symm,
    (d18_28 s h).symm,
    (d18_29 s h).symm,
    (d19_20 s h).symm,
    (d19_21 s h).symm,
    (d19_22 s h).symm,
    (d19_23 s h).symm,
    (d19_24 s h).symm,
    (d19_25 s h).symm,
    (d19_26 s h).symm,
    (d19_27 s h).symm,
    (d19_28 s h).symm,
    (d19_29 s h).symm,
    (d20_21 s h).symm,
    (d20_22 s h).symm,
    (d20_23 s h).symm,
    (d20_24 s h).symm,
    (d20_25 s h).symm,
    (d20_26 s h).symm,
    (d20_27 s h).symm,
    (d20_28 s h).symm,
    (d20_29 s h).symm,
    (d21_22 s h).symm,
    (d21_23 s h).symm,
    (d21_24 s h).symm,
    (d21_25 s h).symm,
    (d21_26 s h).symm,
    (d21_27 s h).symm,
    (d21_28 s h).symm,
    (d21_29 s h).symm,
    (d22_23 s h).symm,
    (d22_24 s h).symm,
    (d22_25 s h).symm,
    (d22_26 s h).symm,
    (d22_27 s h).symm,
    (d22_28 s h).symm,
    (d22_29 s h).symm,
    (d23_24 s h).symm,
    (d23_25 s h).symm,
    (d23_26 s h).symm,
    (d23_27 s h).symm,
    (d23_28 s h).symm,
    (d23_29 s h).symm,
    (d24_25 s h).symm,
    (d24_26 s h).symm,
    (d24_27 s h).symm,
    (d24_28 s h).symm,
    (d24_29 s h).symm,
    (d25_26 s h).symm,
    (d25_27 s h).symm,
    (d25_28 s h).symm,
    (d25_29 s h).symm,
    (d26_27 s h).symm,
    (d26_28 s h).symm,
    (d26_29 s h).symm,
    (d27_28 s h).symm,
    (d27_29 s h).symm,
    (d28_29 s h).symm]
theorem fifteen_nodup (s : Fin 7 → ℝ) (h : StrictMono s) :
    ∃ U V : Multiset Pt, U.card = 15 ∧ V.card = 15 ∧ U ≠ V ∧
      U.Nodup ∧ V.Nodup ∧
      ∀ i : Fin 7, U.map (fun p => p.1 + s i * p.2) = V.map (fun p => p.1 + s i * p.2) := by
  refine ⟨left s, right s, left_size s, right_size s, distinct s h, left_nodup s h, right_nodup s h, ?_⟩
  intro i
  fin_cases i
  · exact row0 s
  · exact row1 s
  · exact row2 s
  · exact row3 s
  · exact row4 s
  · exact row5 s
  · exact row6 s

theorem all_rows_nodup (a b : Fin 7 → ℝ) :
    ∃ U V : Multiset (ℝ × ℝ), U.card = 15 ∧ V.card = 15 ∧ U ≠ V ∧ U.Nodup ∧ V.Nodup ∧
      ∀ i : Fin 7, U.map (fun p => a i * p.1 + b i * p.2) =
                   V.map (fun p => a i * p.1 + b i * p.2) := by
  obtain ⟨c,s,h,cover⟩ := chart a b
  obtain ⟨U,V,l,r,ne,nu,nv,eq⟩ := fifteen_nodup s h
  let F : Pt → Pt := fun p => (p.1,p.2+c*p.1)
  have inj : Function.Injective F := by
    have li : Function.LeftInverse (fun p : Pt => (p.1,p.2-c*p.1)) F := by
      intro p
      simp [F]
    exact li.injective
  refine ⟨U.map F,V.map F,(Multiset.card_map _ _).trans l,
    (Multiset.card_map _ _).trans r, (Multiset.map_injective inj).ne ne, nu.map inj, nv.map inj,?_⟩
  intro i
  obtain ⟨j,hj⟩ := cover i
  let D := fun t : ℝ => (a i+c*b i)*t
  have chart_eq : (fun p : Pt => a i * p.1 + b i * p.2) ∘ F =
      D ∘ (fun p : Pt => p.1 + s j * p.2) := by
    funext p
    change a i*p.1 + b i*(p.2+c*p.1) = (a i+c*b i)*(p.1+s j*p.2)
    calc
      _ = (a i+c*b i)*p.1 + b i*p.2 := by ring
      _ = (a i+c*b i)*(p.1+s j*p.2) := by rw [mul_add,←mul_assoc,←hj]
  rw [Multiset.map_map, Multiset.map_map, chart_eq,
    ←Multiset.map_map, ←Multiset.map_map, eq j]


theorem all_rows_finset (a b : Fin 7 → ℝ) :
    ∃ U V : Finset Pt, U.card = 15 ∧ V.card = 15 ∧ U ≠ V ∧
      ∀ i : Fin 7, U.val.map (fun p => a i * p.1 + b i * p.2) =
                   V.val.map (fun p => a i * p.1 + b i * p.2) := by
  obtain ⟨U,V,l,r,ne,nu,nv,eq⟩ := all_rows_nodup a b
  exact ⟨⟨U,nu⟩,⟨V,nv⟩,l,r,(fun h => ne (congrArg Finset.val h)),eq⟩
end
end Fano
#print axioms Fano.all_rows_finset

