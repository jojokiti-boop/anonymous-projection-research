import Motion23Target
open scoped Classical
noncomputable section
namespace F23

/-- Nullity of the chosen map suffices at the same array. No symmetry
or nondegeneracy is assumed of the algebraic bilinear form. -/
def tests23 {I V E W : Type} (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  ∀ B : (E → ℝ) →ₗ[ℝ] (E → ℝ) →ₗ[ℝ] ℝ,
    (∀ j k, IsAlgebraic ℚ (B (Pi.single j 1) (Pi.single k 1))) →
    (∀ v w, B (A v) (A w) = 0) →
    ∀ Y : RMap V E, (∀ i, C i (Y (H i)) = 0) → ∀ v w, B (Y v) (Y w) = 0

/-- Motion at one map transfers bilinear tests over the whole fixed fibre. -/
def TransferClaim : Prop :=
  ∀ {I V E W : Type} [Fintype E] (C : I → RMap E W), fixed23 ℚ C →
    ∀ (H : I → V → ℝ) (A : RMap V E), motion23 C H A → tests23 C H A

end F23
