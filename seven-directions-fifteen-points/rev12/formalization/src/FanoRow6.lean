import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge6_0 (s : Slopes) : observe (s 6) (p00 s) = observe (s 6) (p18 s) := by
  unfold observe p00 p18
  dsimp only
  ring

theorem edge6_1 (s : Slopes) : observe (s 6) (p01 s) = observe (s 6) (p24 s) := by
  unfold observe p01 p24
  dsimp only
  ring

theorem edge6_2 (s : Slopes) : observe (s 6) (p02 s) = observe (s 6) (p22 s) := by
  unfold observe p02 p22
  dsimp only
  ring

theorem edge6_3 (s : Slopes) : observe (s 6) (p03 s) = observe (s 6) (p21 s) := by
  unfold observe p03 p21
  dsimp only
  ring

theorem edge6_4 (s : Slopes) : observe (s 6) (p04 s) = observe (s 6) (p16 s) := by
  unfold observe p04 p16
  dsimp only
  ring

theorem edge6_5 (s : Slopes) : observe (s 6) (p05 s) = observe (s 6) (p26 s) := by
  unfold observe p05 p26
  dsimp only
  ring

theorem edge6_6 (s : Slopes) : observe (s 6) (p06 s) = observe (s 6) (p15 s) := by
  unfold observe p06 p15
  dsimp only
  ring

theorem edge6_7 (s : Slopes) : observe (s 6) (p07 s) = observe (s 6) (p25 s) := by
  unfold observe p07 p25
  dsimp only
  ring

theorem edge6_8 (s : Slopes) : observe (s 6) (p08 s) = observe (s 6) (p20 s) := by
  unfold observe p08 p20
  dsimp only
  ring

theorem edge6_9 (s : Slopes) : observe (s 6) (p09 s) = observe (s 6) (p19 s) := by
  unfold observe p09 p19
  dsimp only
  ring

theorem edge6_10 (s : Slopes) : observe (s 6) (p10 s) = observe (s 6) (p17 s) := by
  unfold observe p10 p17
  dsimp only
  ring

theorem edge6_11 (s : Slopes) : observe (s 6) (p11 s) = observe (s 6) (p23 s) := by
  unfold observe p11 p23
  dsimp only
  ring

theorem edge6_12 (s : Slopes) : observe (s 6) (p12 s) = observe (s 6) (p28 s) := by
  unfold observe p12 p28
  dsimp only
  ring

theorem edge6_13 (s : Slopes) : observe (s 6) (p13 s) = observe (s 6) (p29 s) := by
  unfold observe p13 p29
  dsimp only
  ring

theorem edge6_14 (s : Slopes) : observe (s 6) (p14 s) = observe (s 6) (p27 s) := by
  unfold observe p14 p27
  dsimp only
  ring

theorem row6 (s : Slopes) : (left s).map (observe (s 6)) = (right s).map (observe (s 6)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge6_0, edge6_1, edge6_2, edge6_3, edge6_4, edge6_5, edge6_6, edge6_7, edge6_8, edge6_9, edge6_10, edge6_11, edge6_12, edge6_13, edge6_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
