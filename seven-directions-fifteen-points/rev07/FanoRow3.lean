import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge3_0 (s : Slopes) : observe (s 3) (p00 s) = observe (s 3) (p29 s) := by
  unfold observe p00 p29
  dsimp only
  ring

theorem edge3_1 (s : Slopes) : observe (s 3) (p01 s) = observe (s 3) (p23 s) := by
  unfold observe p01 p23
  dsimp only
  ring

theorem edge3_2 (s : Slopes) : observe (s 3) (p02 s) = observe (s 3) (p25 s) := by
  unfold observe p02 p25
  dsimp only
  ring

theorem edge3_3 (s : Slopes) : observe (s 3) (p03 s) = observe (s 3) (p20 s) := by
  unfold observe p03 p20
  dsimp only
  ring

theorem edge3_4 (s : Slopes) : observe (s 3) (p04 s) = observe (s 3) (p18 s) := by
  unfold observe p04 p18
  dsimp only
  ring

theorem edge3_5 (s : Slopes) : observe (s 3) (p05 s) = observe (s 3) (p19 s) := by
  unfold observe p05 p19
  dsimp only
  ring

theorem edge3_6 (s : Slopes) : observe (s 3) (p06 s) = observe (s 3) (p24 s) := by
  unfold observe p06 p24
  dsimp only
  ring

theorem edge3_7 (s : Slopes) : observe (s 3) (p07 s) = observe (s 3) (p17 s) := by
  unfold observe p07 p17
  dsimp only
  ring

theorem edge3_8 (s : Slopes) : observe (s 3) (p08 s) = observe (s 3) (p28 s) := by
  unfold observe p08 p28
  dsimp only
  ring

theorem edge3_9 (s : Slopes) : observe (s 3) (p09 s) = observe (s 3) (p27 s) := by
  unfold observe p09 p27
  dsimp only
  ring

theorem edge3_10 (s : Slopes) : observe (s 3) (p10 s) = observe (s 3) (p22 s) := by
  unfold observe p10 p22
  dsimp only
  ring

theorem edge3_11 (s : Slopes) : observe (s 3) (p11 s) = observe (s 3) (p15 s) := by
  unfold observe p11 p15
  dsimp only
  ring

theorem edge3_12 (s : Slopes) : observe (s 3) (p12 s) = observe (s 3) (p21 s) := by
  unfold observe p12 p21
  dsimp only
  ring

theorem edge3_13 (s : Slopes) : observe (s 3) (p13 s) = observe (s 3) (p16 s) := by
  unfold observe p13 p16
  dsimp only
  ring

theorem edge3_14 (s : Slopes) : observe (s 3) (p14 s) = observe (s 3) (p26 s) := by
  unfold observe p14 p26
  dsimp only
  ring

theorem row3 (s : Slopes) : (left s).map (observe (s 3)) = (right s).map (observe (s 3)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge3_0, edge3_1, edge3_2, edge3_3, edge3_4, edge3_5, edge3_6, edge3_7, edge3_8, edge3_9, edge3_10, edge3_11, edge3_12, edge3_13, edge3_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
