import Transfer23Target
import Flags23
import Differential23
open scoped Classical
open LinearMap
noncomputable section
namespace F23

/-- Differentiating the nullity identity gives a mixed identity against
every solution. Its derivative in the direction of that solution gives
two copies of the desired term. All other terms are mixed identities
again, including the term from the varying solution itself. -/
theorem transferClaim : TransferClaim := by
  intro I V E W _ C hc H A hm B hb ha
  have move (Y : RMap V E) (hy : ∀ i, C i (Y (H i)) = 0) :
      ∃ d : Derivation ℚ ℝ ℝ, (∀ i, (fun j => d (H i j)) = 0) ∧
        ∀ v, (fun e => d (A v e)) = Y v + A (fun j => d (v j)) := by
    obtain ⟨d,dh,da⟩ := hm 0 Y (by intro i; simpa using hy i)
    exact ⟨d, fun i => funext (dh i), da⟩
  have mixed (Y : RMap V E) (hy : ∀ i, C i (Y (H i)) = 0) (v w : V → ℝ) :
      B (Y v) (A w) + B (A v) (Y w) = 0 := by
    obtain ⟨d,_,da⟩ := move Y hy
    have eq := bilinearDiff23 B hb d (A v) (A w)
    rw [ha, map_zero, da, da] at eq
    simpa only [map_add, LinearMap.add_apply, ha, add_zero] using eq.symm
  intro Y hy v w
  obtain ⟨d,dh,da⟩ := move Y hy
  let Z := derivMap23 d Y
  have hz (i) : C i (Z (H i)) = 0 := by
    have eq := incidenceDiff23 C hc H Y hy d i
    rw [dh i, map_zero, add_zero] at eq
    exact eq
  let dv := fun j => d (v j)
  let dw := fun j => d (w j)
  have dy (u) : (fun e => d (Y u e)) = Z u + Y (fun j => d (u j)) :=
    (sub_add_cancel _ _).symm
  have eq := congrArg d (mixed Y hy v w)
  rw [map_add, map_zero, bilinearDiff23 B hb, bilinearDiff23 B hb, dy, dy, da, da] at eq
  simp only [map_add, LinearMap.add_apply] at eq
  apply add_self_eq_zero.mp
  calc
    _ = (B (Y v) (Y w) + B (Y v) (Y w)) +
        (B (Z v) (A w) + B (A v) (Z w)) +
        (B (Y dv) (A w) + B (A dv) (Y w)) +
        (B (Y v) (A dw) + B (A v) (Y dw)) := by
          rw [mixed Z hz, mixed Y hy, mixed Y hy, add_zero, add_zero, add_zero]
    _ = 0 := by
      apply Eq.trans _ eq
      dsimp only [dv, dw]
      abel

end F23
