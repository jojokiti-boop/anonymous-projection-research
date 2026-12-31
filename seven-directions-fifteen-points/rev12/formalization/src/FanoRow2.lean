import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge2_0 (s : Slopes) : observe (s 2) (p00 s) = observe (s 2) (p16 s) := by
  unfold observe p00 p16
  dsimp only
  ring

theorem edge2_1 (s : Slopes) : observe (s 2) (p01 s) = observe (s 2) (p17 s) := by
  unfold observe p01 p17
  dsimp only
  ring

theorem edge2_2 (s : Slopes) : observe (s 2) (p02 s) = observe (s 2) (p15 s) := by
  unfold observe p02 p15
  dsimp only
  ring

theorem edge2_3 (s : Slopes) : observe (s 2) (p03 s) = observe (s 2) (p25 s) := by
  unfold observe p03 p25
  dsimp only
  ring

theorem edge2_4 (s : Slopes) : observe (s 2) (p04 s) = observe (s 2) (p29 s) := by
  unfold observe p04 p29
  dsimp only
  ring

theorem edge2_5 (s : Slopes) : observe (s 2) (p05 s) = observe (s 2) (p23 s) := by
  unfold observe p05 p23
  dsimp only
  ring

theorem edge2_6 (s : Slopes) : observe (s 2) (p06 s) = observe (s 2) (p27 s) := by
  unfold observe p06 p27
  dsimp only
  ring

theorem edge2_7 (s : Slopes) : observe (s 2) (p07 s) = observe (s 2) (p19 s) := by
  unfold observe p07 p19
  dsimp only
  ring

theorem edge2_8 (s : Slopes) : observe (s 2) (p08 s) = observe (s 2) (p26 s) := by
  unfold observe p08 p26
  dsimp only
  ring

theorem edge2_9 (s : Slopes) : observe (s 2) (p09 s) = observe (s 2) (p21 s) := by
  unfold observe p09 p21
  dsimp only
  ring

theorem edge2_10 (s : Slopes) : observe (s 2) (p10 s) = observe (s 2) (p28 s) := by
  unfold observe p10 p28
  dsimp only
  ring

theorem edge2_11 (s : Slopes) : observe (s 2) (p11 s) = observe (s 2) (p20 s) := by
  unfold observe p11 p20
  dsimp only
  ring

theorem edge2_12 (s : Slopes) : observe (s 2) (p12 s) = observe (s 2) (p24 s) := by
  unfold observe p12 p24
  dsimp only
  ring

theorem edge2_13 (s : Slopes) : observe (s 2) (p13 s) = observe (s 2) (p18 s) := by
  unfold observe p13 p18
  dsimp only
  ring

theorem edge2_14 (s : Slopes) : observe (s 2) (p14 s) = observe (s 2) (p22 s) := by
  unfold observe p14 p22
  dsimp only
  ring

theorem row2 (s : Slopes) : (left s).map (observe (s 2)) = (right s).map (observe (s 2)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge2_0, edge2_1, edge2_2, edge2_3, edge2_4, edge2_5, edge2_6, edge2_7, edge2_8, edge2_9, edge2_10, edge2_11, edge2_12, edge2_13, edge2_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
