import Base25
namespace F25

theorem sqrt25 (x : ℝ) (h : 0 < x) : ∃ y : ℝ, y^2 = x := by
  have cont : Continuous (fun y : ℝ => y^2) := continuous_id.pow 2
  apply intermediate_value_univ 0 (x+1) cont
  exact ⟨by simpa using h.le, by nlinarith [sq_nonneg x]⟩

end F25
