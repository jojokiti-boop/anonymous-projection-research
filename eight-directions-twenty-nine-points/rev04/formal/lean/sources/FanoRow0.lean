import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge0_0 (s : Slopes) : observe (s 0) (p00 s) = observe (s 0) (p15 s) := by
  unfold observe p00 p15
  dsimp only
  ring

theorem edge0_1 (s : Slopes) : observe (s 0) (p01 s) = observe (s 0) (p16 s) := by
  unfold observe p01 p16
  dsimp only
  ring

theorem edge0_2 (s : Slopes) : observe (s 0) (p02 s) = observe (s 0) (p17 s) := by
  unfold observe p02 p17
  dsimp only
  ring

theorem edge0_3 (s : Slopes) : observe (s 0) (p03 s) = observe (s 0) (p18 s) := by
  unfold observe p03 p18
  dsimp only
  ring

theorem edge0_4 (s : Slopes) : observe (s 0) (p04 s) = observe (s 0) (p19 s) := by
  unfold observe p04 p19
  dsimp only
  ring

theorem edge0_5 (s : Slopes) : observe (s 0) (p05 s) = observe (s 0) (p20 s) := by
  unfold observe p05 p20
  dsimp only
  ring

theorem edge0_6 (s : Slopes) : observe (s 0) (p06 s) = observe (s 0) (p21 s) := by
  unfold observe p06 p21
  dsimp only
  ring

theorem edge0_7 (s : Slopes) : observe (s 0) (p07 s) = observe (s 0) (p22 s) := by
  unfold observe p07 p22
  dsimp only
  ring

theorem edge0_8 (s : Slopes) : observe (s 0) (p08 s) = observe (s 0) (p23 s) := by
  unfold observe p08 p23
  dsimp only
  ring

theorem edge0_9 (s : Slopes) : observe (s 0) (p09 s) = observe (s 0) (p24 s) := by
  unfold observe p09 p24
  dsimp only
  ring

theorem edge0_10 (s : Slopes) : observe (s 0) (p10 s) = observe (s 0) (p25 s) := by
  unfold observe p10 p25
  dsimp only
  ring

theorem edge0_11 (s : Slopes) : observe (s 0) (p11 s) = observe (s 0) (p26 s) := by
  unfold observe p11 p26
  dsimp only
  ring

theorem edge0_12 (s : Slopes) : observe (s 0) (p12 s) = observe (s 0) (p27 s) := by
  unfold observe p12 p27
  dsimp only
  ring

theorem edge0_13 (s : Slopes) : observe (s 0) (p13 s) = observe (s 0) (p28 s) := by
  unfold observe p13 p28
  dsimp only
  ring

theorem edge0_14 (s : Slopes) : observe (s 0) (p14 s) = observe (s 0) (p29 s) := by
  unfold observe p14 p29
  dsimp only
  ring

theorem row0 (s : Slopes) : (left s).map (observe (s 0)) = (right s).map (observe (s 0)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge0_0, edge0_1, edge0_2, edge0_3, edge0_4, edge0_5, edge0_6, edge0_7, edge0_8, edge0_9, edge0_10, edge0_11, edge0_12, edge0_13, edge0_14]
end Fano
