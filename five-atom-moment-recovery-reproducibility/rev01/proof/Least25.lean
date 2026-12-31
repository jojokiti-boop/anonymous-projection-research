import Least25Target
import Finish25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

theorem leastClaim : LeastClaim := by
  intro k hk
  obtain ⟨⟨_,_,_,⟨G,hG⟩,ok⟩,lower⟩ := finishClaim k hk
  have minimal (m : ℕ) (H : Fin m → Fin k → ℝ) (h : recovers H) : 2*k ≤ m := by
    by_contra h'
    obtain ⟨X,Y,a,b⟩ := lower m (by omega) H
    exact b (h X Y (unitMass 5) ⟨fun _ => zero_le_one,fun _ => zero_le_one⟩ a)
  refine ⟨⟨⟨_,ok _ hG⟩,?_⟩,⟨⟨G,ok _ hG⟩,?_⟩⟩
  · rintro m ⟨H,h⟩
    exact minimal m H h
  · rintro m ⟨H,h⟩
    exact minimal m _ h
end F25
