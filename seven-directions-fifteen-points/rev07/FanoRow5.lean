import FanoPoints
namespace Fano
set_option maxHeartbeats 3000000
theorem edge5_0 (s : Slopes) : observe (s 5) (p00 s) = observe (s 5) (p21 s) := by
  unfold observe p00 p21
  dsimp only
  ring

theorem edge5_1 (s : Slopes) : observe (s 5) (p01 s) = observe (s 5) (p28 s) := by
  unfold observe p01 p28
  dsimp only
  ring

theorem edge5_2 (s : Slopes) : observe (s 5) (p02 s) = observe (s 5) (p20 s) := by
  unfold observe p02 p20
  dsimp only
  ring

theorem edge5_3 (s : Slopes) : observe (s 5) (p03 s) = observe (s 5) (p15 s) := by
  unfold observe p03 p15
  dsimp only
  ring

theorem edge5_4 (s : Slopes) : observe (s 5) (p04 s) = observe (s 5) (p22 s) := by
  unfold observe p04 p22
  dsimp only
  ring

theorem edge5_5 (s : Slopes) : observe (s 5) (p05 s) = observe (s 5) (p27 s) := by
  unfold observe p05 p27
  dsimp only
  ring

theorem edge5_6 (s : Slopes) : observe (s 5) (p06 s) = observe (s 5) (p18 s) := by
  unfold observe p06 p18
  dsimp only
  ring

theorem edge5_7 (s : Slopes) : observe (s 5) (p07 s) = observe (s 5) (p29 s) := by
  unfold observe p07 p29
  dsimp only
  ring

theorem edge5_8 (s : Slopes) : observe (s 5) (p08 s) = observe (s 5) (p16 s) := by
  unfold observe p08 p16
  dsimp only
  ring

theorem edge5_9 (s : Slopes) : observe (s 5) (p09 s) = observe (s 5) (p26 s) := by
  unfold observe p09 p26
  dsimp only
  ring

theorem edge5_10 (s : Slopes) : observe (s 5) (p10 s) = observe (s 5) (p24 s) := by
  unfold observe p10 p24
  dsimp only
  ring

theorem edge5_11 (s : Slopes) : observe (s 5) (p11 s) = observe (s 5) (p25 s) := by
  unfold observe p11 p25
  dsimp only
  ring

theorem edge5_12 (s : Slopes) : observe (s 5) (p12 s) = observe (s 5) (p17 s) := by
  unfold observe p12 p17
  dsimp only
  ring

theorem edge5_13 (s : Slopes) : observe (s 5) (p13 s) = observe (s 5) (p23 s) := by
  unfold observe p13 p23
  dsimp only
  ring

theorem edge5_14 (s : Slopes) : observe (s 5) (p14 s) = observe (s 5) (p19 s) := by
  unfold observe p14 p19
  dsimp only
  ring

theorem row5 (s : Slopes) : (left s).map (observe (s 5)) = (right s).map (observe (s 5)) := by
  simp only [left, right, Multiset.map_add, Multiset.map_singleton,
    edge5_0, edge5_1, edge5_2, edge5_3, edge5_4, edge5_5, edge5_6, edge5_7, edge5_8, edge5_9, edge5_10, edge5_11, edge5_12, edge5_13, edge5_14]
  letI : Std.Commutative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_comm⟩
  letI : Std.Associative (fun x y : Multiset ℝ => x+y) := ⟨Multiset.add_assoc⟩
  ac_rfl
end Fano
