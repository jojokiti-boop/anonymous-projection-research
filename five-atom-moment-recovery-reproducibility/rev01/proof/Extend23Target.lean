import Param22

namespace F23

/-- A simultaneous independent extension exists for every prescribed finite
parameter family, including empty parameter and coefficient types. -/
def ExtendClaim : Prop :=
  ∀ {D I : Type} [Fintype D] [Fintype I] (h : D → ℝ),
    Function.Injective (F22.val22 h) →
    ∃ t : I → ℝ, Function.Injective (F22.val22 (F22.joint22 h t))

end F23
