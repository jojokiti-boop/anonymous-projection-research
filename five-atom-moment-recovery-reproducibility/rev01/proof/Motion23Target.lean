import Mathlib.Algebra.Algebra.Rat
import Grass23Target
import Param22
open Module LinearMap F22 F18
open scoped Classical
noncomputable section
namespace F23

abbrev RMap (V E : Type) := (V → ℝ) →ₗ[ℝ] (E → ℝ)
variable {I V E W : Type}
def motion23 (C : I → RMap E W) (H : I → V → ℝ) (A : RMap V E) : Prop :=
  ∀ (U : I → V → ℝ) (Y : RMap V E),
    (∀ i, C i (Y (H i) + A (U i)) = 0) →
    ∃ d : Derivation ℚ ℝ ℝ, (∀ i j, d (H i j) = U i j) ∧
      ∀ v : V → ℝ, (fun e => d (A v e)) = Y v + A (fun j => d (v j))

/-- Variation of a linear map. -/
def derivMap23 (d : Derivation ℚ ℝ ℝ) (A : RMap V E) : RMap V E where
  toFun v := (fun e => d (A v e)) - A (fun j => d (v j))
  map_add' := by
    intro x y
    have ex : (fun j => d ((x + y) j)) = (fun j => d (x j)) + (fun j => d (y j)) :=
      funext fun _ => map_add d _ _
    rw [ex, map_add, map_add, ← add_sub_add_comm]
    congr 1
    funext e
    exact map_add d _ _
  map_smul' := by
    intro a x
    have ex : (fun j => d ((a • x) j)) = a • (fun j => d (x j)) + d a • x := by
      funext j
      change d (a * x j) = a * d (x j) + d a * x j
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (d a)]
    rw [ex, map_smul, map_add, map_smul, map_smul, RingHom.id_apply, smul_sub]
    funext e
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, d.leibniz]
    ring

theorem derivMap23_entry (d : Derivation ℚ ℝ ℝ) (A : RMap V E) (v : V) (e : E) :
    derivMap23 d A (Pi.single v 1) e = d (A (Pi.single v 1) e) := by
  have hz : (fun j => d ((Pi.single v 1 : V → ℝ) j)) = 0 := by
    funext j
    by_cases hj : j = v <;> simp [Pi.single_apply, hj]
  change ((fun i => d (A (Pi.single v 1) i)) - A _) e = _
  rw [hz, map_zero, sub_zero]

end F23
