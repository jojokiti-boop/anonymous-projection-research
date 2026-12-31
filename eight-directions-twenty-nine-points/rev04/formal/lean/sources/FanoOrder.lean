import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem rise15 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p15 s).2 := by
  have eq : (p15 s).2 - (p00 s).2 = (s 2 - s 1) * (s 4 - s 3) * (s 6 - s 5) := by
    unfold p15 p00
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 2 by decide))) (sub_pos.mpr (h (show (3:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above15 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p15 s).2 :=
  rise15 s h

theorem rise16 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p16 s).2 := by
  have eq : (p16 s).2 - (p00 s).2 = (s 1 - s 0) * (s 6 - s 3) * (s 5 - s 4) := by
    unfold p16 p00
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 1 by decide))) (sub_pos.mpr (h (show (3:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above16 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p16 s).2 :=
  rise16 s h

theorem rise2 (s : Slopes) (h : StrictMono s) : (p16 s).2 < (p02 s).2 := by
  have eq : (p02 s).2 - (p16 s).2 = (s 2 - s 0) * (s 4 - s 3) * (s 6 - s 5) := by
    unfold p02 p16
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 2 by decide))) (sub_pos.mpr (h (show (3:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above2 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p02 s).2 :=
  lt_trans (above16 s h) (rise2 s h)

theorem rise1 (s : Slopes) (h : StrictMono s) : (p16 s).2 < (p01 s).2 := by
  have eq : (p01 s).2 - (p16 s).2 = (s 2 - s 1) * (s 5 - s 3) * (s 6 - s 4) := by
    unfold p01 p16
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 2 by decide))) (sub_pos.mpr (h (show (3:Fin 7) < 5 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 6 by decide)))
theorem above1 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p01 s).2 :=
  lt_trans (above16 s h) (rise1 s h)

theorem rise17 (s : Slopes) (h : StrictMono s) : (p02 s).2 < (p17 s).2 := by
  have eq : (p17 s).2 - (p02 s).2 = (s 2 - s 1) * (s 6 - s 3) * (s 5 - s 4) := by
    unfold p17 p02
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 2 by decide))) (sub_pos.mpr (h (show (3:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above17 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p17 s).2 :=
  lt_trans (above2 s h) (rise17 s h)

theorem rise18 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p18 s).2 := by
  have eq : (p18 s).2 - (p00 s).2 = (s 5 - s 0) * (s 4 - s 1) * (s 3 - s 2) := by
    unfold p18 p00
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 5 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))
theorem above18 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p18 s).2 :=
  rise18 s h

theorem rise3 (s : Slopes) (h : StrictMono s) : (p18 s).2 < (p03 s).2 := by
  have eq : (p03 s).2 - (p18 s).2 = (s 3 - s 1) * (s 4 - s 2) * (s 6 - s 5) := by
    unfold p03 p18
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 3 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above3 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p03 s).2 :=
  lt_trans (above18 s h) (rise3 s h)

theorem rise4 (s : Slopes) (h : StrictMono s) : (p18 s).2 < (p04 s).2 := by
  have eq : (p04 s).2 - (p18 s).2 = (s 1 - s 0) * (s 6 - s 2) * (s 5 - s 4) := by
    unfold p04 p18
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 1 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above4 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p04 s).2 :=
  lt_trans (above18 s h) (rise4 s h)

theorem rise6 (s : Slopes) (h : StrictMono s) : (p18 s).2 < (p06 s).2 := by
  have eq : (p06 s).2 - (p18 s).2 = (s 6 - s 0) * (s 2 - s 1) * (s 4 - s 3) := by
    unfold p06 p18
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 2 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 4 by decide)))
theorem above6 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p06 s).2 :=
  lt_trans (above18 s h) (rise6 s h)

theorem rise21 (s : Slopes) (h : StrictMono s) : (p06 s).2 < (p21 s).2 := by
  have eq : (p21 s).2 - (p06 s).2 = (s 4 - s 1) * (s 3 - s 2) * (s 6 - s 5) := by
    unfold p21 p06
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 4 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above21 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p21 s).2 :=
  lt_trans (above6 s h) (rise21 s h)

theorem rise20 (s : Slopes) (h : StrictMono s) : (p04 s).2 < (p20 s).2 := by
  have eq : (p20 s).2 - (p04 s).2 = (s 3 - s 0) * (s 4 - s 2) * (s 6 - s 5) := by
    unfold p20 p04
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 3 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above20 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p20 s).2 :=
  lt_trans (above4 s h) (rise20 s h)

theorem rise22 (s : Slopes) (h : StrictMono s) : (p06 s).2 < (p22 s).2 := by
  have eq : (p22 s).2 - (p06 s).2 = (s 1 - s 0) * (s 6 - s 2) * (s 5 - s 3) := by
    unfold p22 p06
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 1 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 5 by decide)))
theorem above22 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p22 s).2 :=
  lt_trans (above6 s h) (rise22 s h)

theorem rise19 (s : Slopes) (h : StrictMono s) : (p04 s).2 < (p19 s).2 := by
  have eq : (p19 s).2 - (p04 s).2 = (s 3 - s 1) * (s 5 - s 2) * (s 6 - s 4) := by
    unfold p19 p04
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 3 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 5 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 6 by decide)))
theorem above19 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p19 s).2 :=
  lt_trans (above4 s h) (rise19 s h)

theorem rise24 (s : Slopes) (h : StrictMono s) : (p06 s).2 < (p24 s).2 := by
  have eq : (p24 s).2 - (p06 s).2 = (s 2 - s 0) * (s 6 - s 1) * (s 5 - s 4) := by
    unfold p24 p06
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 2 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above24 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p24 s).2 :=
  lt_trans (above6 s h) (rise24 s h)

theorem rise5 (s : Slopes) (h : StrictMono s) : (p20 s).2 < (p05 s).2 := by
  have eq : (p05 s).2 - (p20 s).2 = (s 3 - s 1) * (s 6 - s 2) * (s 5 - s 4) := by
    unfold p05 p20
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 3 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above5 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p05 s).2 :=
  lt_trans (above20 s h) (rise5 s h)

theorem rise8 (s : Slopes) (h : StrictMono s) : (p22 s).2 < (p08 s).2 := by
  have eq : (p08 s).2 - (p22 s).2 = (s 4 - s 0) * (s 3 - s 2) * (s 6 - s 5) := by
    unfold p08 p22
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 4 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above8 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p08 s).2 :=
  lt_trans (above22 s h) (rise8 s h)

theorem rise10 (s : Slopes) (h : StrictMono s) : (p22 s).2 < (p10 s).2 := by
  have eq : (p10 s).2 - (p22 s).2 = (s 6 - s 0) * (s 2 - s 1) * (s 5 - s 4) := by
    unfold p10 p22
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 2 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above10 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p10 s).2 :=
  lt_trans (above22 s h) (rise10 s h)

theorem rise9 (s : Slopes) (h : StrictMono s) : (p24 s).2 < (p09 s).2 := by
  have eq : (p09 s).2 - (p24 s).2 = (s 5 - s 1) * (s 3 - s 2) * (s 6 - s 4) := by
    unfold p09 p24
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 5 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 6 by decide)))
theorem above9 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p09 s).2 :=
  lt_trans (above24 s h) (rise9 s h)

theorem rise12 (s : Slopes) (h : StrictMono s) : (p24 s).2 < (p12 s).2 := by
  have eq : (p12 s).2 - (p24 s).2 = (s 3 - s 0) * (s 4 - s 1) * (s 6 - s 5) := by
    unfold p12 p24
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 3 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above12 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p12 s).2 :=
  lt_trans (above24 s h) (rise12 s h)

theorem rise28 (s : Slopes) (h : StrictMono s) : (p10 s).2 < (p28 s).2 := by
  have eq : (p28 s).2 - (p10 s).2 = (s 4 - s 0) * (s 3 - s 1) * (s 6 - s 5) := by
    unfold p28 p10
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 4 by decide))) (sub_pos.mpr (h (show (1:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (5:Fin 7) < 6 by decide)))
theorem above28 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p28 s).2 :=
  lt_trans (above10 s h) (rise28 s h)

theorem rise26 (s : Slopes) (h : StrictMono s) : (p10 s).2 < (p26 s).2 := by
  have eq : (p26 s).2 - (p10 s).2 = (s 5 - s 0) * (s 3 - s 2) * (s 6 - s 4) := by
    unfold p26 p10
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 5 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 6 by decide)))
theorem above26 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p26 s).2 :=
  lt_trans (above10 s h) (rise26 s h)

theorem rise27 (s : Slopes) (h : StrictMono s) : (p12 s).2 < (p27 s).2 := by
  have eq : (p27 s).2 - (p12 s).2 = (s 6 - s 1) * (s 3 - s 2) * (s 5 - s 4) := by
    unfold p27 p12
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above27 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p27 s).2 :=
  lt_trans (above12 s h) (rise27 s h)

theorem rise14 (s : Slopes) (h : StrictMono s) : (p28 s).2 < (p14 s).2 := by
  have eq : (p14 s).2 - (p28 s).2 = (s 6 - s 0) * (s 3 - s 2) * (s 5 - s 4) := by
    unfold p14 p28
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (0:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 3 by decide)))) (sub_pos.mpr (h (show (4:Fin 7) < 5 by decide)))
theorem above14 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p14 s).2 :=
  lt_trans (above28 s h) (rise14 s h)

theorem rise7 (s : Slopes) (h : StrictMono s) : (p22 s).2 < (p07 s).2 := by
  have eq : (p07 s).2 - (p22 s).2 = (s 4 - s 1) * (s 5 - s 2) * (s 6 - s 3) := by
    unfold p07 p22
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 4 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 5 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 6 by decide)))
theorem above7 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p07 s).2 :=
  lt_trans (above22 s h) (rise7 s h)

theorem rise23 (s : Slopes) (h : StrictMono s) : (p08 s).2 < (p23 s).2 := by
  have eq : (p23 s).2 - (p08 s).2 = (s 4 - s 1) * (s 6 - s 2) * (s 5 - s 3) := by
    unfold p23 p08
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 4 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 5 by decide)))
theorem above23 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p23 s).2 :=
  lt_trans (above8 s h) (rise23 s h)

theorem rise25 (s : Slopes) (h : StrictMono s) : (p10 s).2 < (p25 s).2 := by
  have eq : (p25 s).2 - (p10 s).2 = (s 5 - s 1) * (s 4 - s 2) * (s 6 - s 3) := by
    unfold p25 p10
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 5 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 6 by decide)))
theorem above25 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p25 s).2 :=
  lt_trans (above10 s h) (rise25 s h)

theorem rise11 (s : Slopes) (h : StrictMono s) : (p26 s).2 < (p11 s).2 := by
  have eq : (p11 s).2 - (p26 s).2 = (s 5 - s 1) * (s 6 - s 2) * (s 4 - s 3) := by
    unfold p11 p26
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 5 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 6 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 4 by decide)))
theorem above11 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p11 s).2 :=
  lt_trans (above26 s h) (rise11 s h)

theorem rise13 (s : Slopes) (h : StrictMono s) : (p28 s).2 < (p13 s).2 := by
  have eq : (p13 s).2 - (p28 s).2 = (s 6 - s 1) * (s 4 - s 2) * (s 5 - s 3) := by
    unfold p13 p28
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 4 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 5 by decide)))
theorem above13 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p13 s).2 :=
  lt_trans (above28 s h) (rise13 s h)

theorem rise29 (s : Slopes) (h : StrictMono s) : (p14 s).2 < (p29 s).2 := by
  have eq : (p29 s).2 - (p14 s).2 = (s 6 - s 1) * (s 5 - s 2) * (s 4 - s 3) := by
    unfold p29 p14
    dsimp only
    ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (sub_pos.mpr (h (show (1:Fin 7) < 6 by decide))) (sub_pos.mpr (h (show (2:Fin 7) < 5 by decide)))) (sub_pos.mpr (h (show (3:Fin 7) < 4 by decide)))
theorem above29 (s : Slopes) (h : StrictMono s) : (p00 s).2 < (p29 s).2 :=
  lt_trans (above14 s h) (rise29 s h)

theorem distinct (s : Slopes) (h : StrictMono s) : left s ≠ right s := by
  have mem : p00 s ∈ left s := by simp [left]
  intro eq
  rw [eq] at mem
  have sep15 : p00 s ≠ p15 s := fun e => (above15 s h).ne (congrArg Prod.snd e)
  have sep16 : p00 s ≠ p16 s := fun e => (above16 s h).ne (congrArg Prod.snd e)
  have sep17 : p00 s ≠ p17 s := fun e => (above17 s h).ne (congrArg Prod.snd e)
  have sep18 : p00 s ≠ p18 s := fun e => (above18 s h).ne (congrArg Prod.snd e)
  have sep19 : p00 s ≠ p19 s := fun e => (above19 s h).ne (congrArg Prod.snd e)
  have sep20 : p00 s ≠ p20 s := fun e => (above20 s h).ne (congrArg Prod.snd e)
  have sep21 : p00 s ≠ p21 s := fun e => (above21 s h).ne (congrArg Prod.snd e)
  have sep22 : p00 s ≠ p22 s := fun e => (above22 s h).ne (congrArg Prod.snd e)
  have sep23 : p00 s ≠ p23 s := fun e => (above23 s h).ne (congrArg Prod.snd e)
  have sep24 : p00 s ≠ p24 s := fun e => (above24 s h).ne (congrArg Prod.snd e)
  have sep25 : p00 s ≠ p25 s := fun e => (above25 s h).ne (congrArg Prod.snd e)
  have sep26 : p00 s ≠ p26 s := fun e => (above26 s h).ne (congrArg Prod.snd e)
  have sep27 : p00 s ≠ p27 s := fun e => (above27 s h).ne (congrArg Prod.snd e)
  have sep28 : p00 s ≠ p28 s := fun e => (above28 s h).ne (congrArg Prod.snd e)
  have sep29 : p00 s ≠ p29 s := fun e => (above29 s h).ne (congrArg Prod.snd e)
  simp only [right, Multiset.mem_add, Multiset.mem_singleton, sep15, sep16, sep17, sep18, sep19, sep20, sep21, sep22, sep23, sep24, sep25, sep26, sep27, sep28, sep29, or_self] at mem
end Fano
