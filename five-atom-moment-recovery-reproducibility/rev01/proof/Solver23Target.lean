import Motion23Target
import Pivot23

open scoped Classical
namespace F23

/-- Free coordinates on the solution space can be taken from the entries
of a solution matrix, including when the only solution is zero. -/
def SolverClaim : Prop :=
  ∀ {I V E W : Type} [Fintype V] [Fintype E] (C : I → RMap E W) (H : I → V → ℝ),
    ∃ (J : Type) (_ : Fintype J) (p : J → V × E)
      (b : (LinearMap.ker (F18.incidence C H)) ≃ₗ[ℝ] (J → ℝ)),
      ∀ X : LinearMap.ker (F18.incidence C H), ∀ j,
        b X j = X.val (Pi.single (p j).1 1) (p j).2
end F23
