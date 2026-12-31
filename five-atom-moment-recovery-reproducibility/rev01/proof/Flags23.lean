import Flags23Target
import Grass23
open scoped Classical
open LinearMap
noncomputable section
namespace F23

variable {I V E W : Type}

/-- Move one reported vector to an arbitrary first variation in its whole
slice, while keeping the map fixed to first order. -/
private theorem slotDiff23 {C : I → RMap E W} {H : I → V → ℝ} {A : RMap V E}
    (hm : motion23 C H A) (i : I) (v : V → ℝ) (hv : C i (A v) = 0) :
    ∃ d : Derivation ℚ ℝ ℝ, (fun e => d (A (H i) e)) = A v ∧
      ∀ u, (fun e => d (A u e)) = A (fun j => d (u j)) := by
  let U : I → V → ℝ := Pi.single i v
  have hU : ∀ l, C l ((0 : RMap V E) (H l) + A (U l)) = 0 := by
    intro l
    by_cases h : l = i
    · subst l
      simpa [U] using hv
    · simp [U, h]
  obtain ⟨d, dh, da⟩ := hm U 0 hU
  have hA : ∀ u, (fun e => d (A u e)) = A (fun j => d (u j)) := by
    intro u
    simpa using da u
  refine ⟨d, ?_, hA⟩
  rw [hA, funext (dh i)]
  simp [U]

theorem bilinearDiff23 [Fintype E]
    (B : (E → ℝ) →ₗ[ℝ] (E → ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ j k, IsAlgebraic ℚ (B (Pi.single j 1) (Pi.single k 1)))
    (d : Derivation ℚ ℝ ℝ) (x y : E → ℝ) :
    d (B x y) = B (fun e => d (x e)) y + B x (fun e => d (y e)) := by
  have expand (a b : E → ℝ) :
      B a b = ∑ j, ∑ k, a j * (b k * B (Pi.single j 1) (Pi.single k 1)) := by
    conv_lhs => rw [← sum23 a, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← sum23 b, map_sum, Finset.mul_sum]
    simp only [map_smul, smul_eq_mul]
  rw [expand, expand, expand, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [d.leibniz, const23 d (hb j k), smul_eq_mul]
  ring

theorem flagsClaim : FlagsClaim := by
  intro I V E W _ C H A h hm
  constructor
  · intro i
    constructor
    · rintro hz _ ⟨v, rfl⟩ hv
      obtain ⟨d, hd, _⟩ := slotDiff23 hm i v hv
      rw [← hd, hz]
      exact funext fun _ => map_zero d
    · exact fun h0 => h0 _ ⟨H i, rfl⟩ (h i)
  · intro B hb i
    constructor
    · rintro hz _ ⟨v, rfl⟩ hv u
      obtain ⟨d, hd, ha⟩ := slotDiff23 hm i v hv
      have he := bilinearDiff23 B hb d (A (H i)) (A u)
      rw [hz, map_zero, hd, ha, hz, add_zero] at he
      exact he.symm
    · exact fun h0 => h0 _ ⟨H i, rfl⟩ (h i)

end F23
