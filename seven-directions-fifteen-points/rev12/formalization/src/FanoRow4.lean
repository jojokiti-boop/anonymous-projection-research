import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge4_0 (s : Slopes) : observe (s 4) (p00 s) = observe (s 4) (p26 s) := by
  unfold observe p00 p26
  dsimp only
  ring

theorem edge4_1 (s : Slopes) : observe (s 4) (p01 s) = observe (s 4) (p19 s) := by
  unfold observe p01 p19
  dsimp only
  ring

theorem edge4_2 (s : Slopes) : observe (s 4) (p02 s) = observe (s 4) (p27 s) := by
  unfold observe p02 p27
  dsimp only
  ring

theorem edge4_3 (s : Slopes) : observe (s 4) (p03 s) = observe (s 4) (p28 s) := by
  unfold observe p03 p28
  dsimp only
  ring

theorem edge4_4 (s : Slopes) : observe (s 4) (p04 s) = observe (s 4) (p24 s) := by
  unfold observe p04 p24
  dsimp only
  ring

theorem edge4_5 (s : Slopes) : observe (s 4) (p05 s) = observe (s 4) (p17 s) := by
  unfold observe p05 p17
  dsimp only
  ring

theorem edge4_6 (s : Slopes) : observe (s 4) (p06 s) = observe (s 4) (p22 s) := by
  unfold observe p06 p22
  dsimp only
  ring

theorem edge4_7 (s : Slopes) : observe (s 4) (p07 s) = observe (s 4) (p23 s) := by
  unfold observe p07 p23
  dsimp only
  ring

theorem edge4_8 (s : Slopes) : observe (s 4) (p08 s) = observe (s 4) (p21 s) := by
  unfold observe p08 p21
  dsimp only
  ring

theorem edge4_9 (s : Slopes) : observe (s 4) (p09 s) = observe (s 4) (p16 s) := by
  unfold observe p09 p16
  dsimp only
  ring

theorem edge4_10 (s : Slopes) : observe (s 4) (p10 s) = observe (s 4) (p18 s) := by
  unfold observe p10 p18
  dsimp only
  ring

theorem edge4_11 (s : Slopes) : observe (s 4) (p11 s) = observe (s 4) (p29 s) := by
  unfold observe p11 p29
  dsimp only
  ring

theorem edge4_12 (s : Slopes) : observe (s 4) (p12 s) = observe (s 4) (p20 s) := by
  unfold observe p12 p20
  dsimp only
  ring

theorem edge4_13 (s : Slopes) : observe (s 4) (p13 s) = observe (s 4) (p25 s) := by
  unfold observe p13 p25
  dsimp only
  ring

theorem edge4_14 (s : Slopes) : observe (s 4) (p14 s) = observe (s 4) (p15 s) := by
  unfold observe p14 p15
  dsimp only
  ring

theorem row4 (s : Slopes) : (left s).map (observe (s 4)) = (right s).map (observe (s 4)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge4_0, edge4_1, edge4_2, edge4_3, edge4_4, edge4_5, edge4_6, edge4_7, edge4_8, edge4_9, edge4_10, edge4_11, edge4_12, edge4_13, edge4_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
