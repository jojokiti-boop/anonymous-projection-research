import Solver23Target

open scoped Classical
namespace F23

/-- Embed the kernel in the space of flattened arrays, apply the
coordinate pivot theorem there, and pull the chart back to the kernel. -/
theorem solverClaim : SolverClaim := by
  intro I V E W _ _ C H
  let S := LinearMap.ker (F18.incidence C H)
  let f : S →ₗ[ℝ] (V × E → ℝ) := {
    toFun := fun X a => X.val (Pi.single a.1 1) a.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro X Y h
    have eq (v : V) : X.val (Pi.single v 1) = Y.val (Pi.single v 1) :=
      funext fun e => congrFun h (v,e)
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have ex : (∑ i, x i • (Pi.single i 1 : V → ℝ)) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [← ex, map_sum, map_sum]
    simp only [map_smul, eq]
  obtain ⟨J, fj, p, b, hb⟩ := pivotClaim (LinearMap.range f)
  let u := LinearEquiv.ofInjective f inj
  exact ⟨J, fj, p, u.trans b, fun X j => hb (u X) j⟩

end F23
