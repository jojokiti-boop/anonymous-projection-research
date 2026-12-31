import Finish24Target
import Close33
import Close43
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

theorem reduceClaim : ReduceClaim := by
  intro k hk
  constructor
  · intro t H J hi C c b hb null A B twin r s D hs par pair
    exact t H J hi C c b hb null A B twin hs par (Or.inr (Or.inr pair))
  · intro t H J hi C c b hb null A B twin r s D hs par cases
    rcases cases with ⟨ra,sa⟩|⟨ra,sa⟩|pair
    · exact close33Claim k hk H J hi C c b hb null A B twin ra sa
    · exact close43Claim k hk H J hi C c b hb null A B twin ra sa
    · exact t H J hi C c b hb null A B twin hs par pair

theorem finishClaim : FinishClaim := by
  intro k hk
  obtain ⟨u,l⟩ := F23.finishClaim k hk
  exact ⟨fun t => u ((reduceClaim k hk).mpr t),l⟩

end F24
