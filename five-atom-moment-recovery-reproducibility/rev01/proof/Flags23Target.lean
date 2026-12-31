import Motion23Target
open scoped Classical
noncomputable section
namespace F23

/-- The zero and radical tests on every slot, including zero reports.
The radical test uses a left radical and needs no symmetry. -/
def flags23 {I V E W : Type} (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  (∀ i, A (H i) = 0 ↔ ∀ x ∈ LinearMap.range A, C i x = 0 → x = 0) ∧
  ∀ B : (E → ℝ) →ₗ[ℝ] (E → ℝ) →ₗ[ℝ] ℝ,
    (∀ j k, IsAlgebraic ℚ (B (Pi.single j 1) (Pi.single k 1))) →
    ∀ i, (∀ v, B (A (H i)) (A v) = 0) ↔
      (∀ x ∈ LinearMap.range A, C i x = 0 → ∀ v, B x (A v) = 0)

/-- The two tests follow from the motion property and incidence alone. -/
def FlagsClaim : Prop :=
  ∀ {I V E W : Type} [Fintype E] (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E),
    (∀ i, C i (A (H i)) = 0) → motion23 C H A → flags23 C H A

end F23
