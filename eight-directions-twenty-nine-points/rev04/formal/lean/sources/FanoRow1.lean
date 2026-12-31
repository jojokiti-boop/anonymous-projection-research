import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge1_0 (s : Slopes) : observe (s 1) (p00 s) = observe (s 1) (p17 s) := by
  unfold observe p00 p17
  dsimp only
  ring

theorem edge1_1 (s : Slopes) : observe (s 1) (p01 s) = observe (s 1) (p15 s) := by
  unfold observe p01 p15
  dsimp only
  ring

theorem edge1_2 (s : Slopes) : observe (s 1) (p02 s) = observe (s 1) (p16 s) := by
  unfold observe p02 p16
  dsimp only
  ring

theorem edge1_3 (s : Slopes) : observe (s 1) (p03 s) = observe (s 1) (p19 s) := by
  unfold observe p03 p19
  dsimp only
  ring

theorem edge1_4 (s : Slopes) : observe (s 1) (p04 s) = observe (s 1) (p20 s) := by
  unfold observe p04 p20
  dsimp only
  ring

theorem edge1_5 (s : Slopes) : observe (s 1) (p05 s) = observe (s 1) (p18 s) := by
  unfold observe p05 p18
  dsimp only
  ring

theorem edge1_6 (s : Slopes) : observe (s 1) (p06 s) = observe (s 1) (p23 s) := by
  unfold observe p06 p23
  dsimp only
  ring

theorem edge1_7 (s : Slopes) : observe (s 1) (p07 s) = observe (s 1) (p21 s) := by
  unfold observe p07 p21
  dsimp only
  ring

theorem edge1_8 (s : Slopes) : observe (s 1) (p08 s) = observe (s 1) (p22 s) := by
  unfold observe p08 p22
  dsimp only
  ring

theorem edge1_9 (s : Slopes) : observe (s 1) (p09 s) = observe (s 1) (p25 s) := by
  unfold observe p09 p25
  dsimp only
  ring

theorem edge1_10 (s : Slopes) : observe (s 1) (p10 s) = observe (s 1) (p26 s) := by
  unfold observe p10 p26
  dsimp only
  ring

theorem edge1_11 (s : Slopes) : observe (s 1) (p11 s) = observe (s 1) (p24 s) := by
  unfold observe p11 p24
  dsimp only
  ring

theorem edge1_12 (s : Slopes) : observe (s 1) (p12 s) = observe (s 1) (p29 s) := by
  unfold observe p12 p29
  dsimp only
  ring

theorem edge1_13 (s : Slopes) : observe (s 1) (p13 s) = observe (s 1) (p27 s) := by
  unfold observe p13 p27
  dsimp only
  ring

theorem edge1_14 (s : Slopes) : observe (s 1) (p14 s) = observe (s 1) (p28 s) := by
  unfold observe p14 p28
  dsimp only
  ring

theorem row1 (s : Slopes) : (left s).map (observe (s 1)) = (right s).map (observe (s 1)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge1_0, edge1_1, edge1_2, edge1_3, edge1_4, edge1_5, edge1_6, edge1_7, edge1_8, edge1_9, edge1_10, edge1_11, edge1_12, edge1_13, edge1_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
