import Order
noncomputable section
namespace F6.Space
open Polynomial Module Finset
variable {K ι : Type} [Field K] {m : ℕ}
def F (y : ι → ℝ) (x z : ℝ) (s : Fin m → K) (B : Fin m → ι → ι → Prop) :
    Submodule K (ι → K[X]) where
  carrier := {p | (∀ v j, (p v).coeff j ≠ 0 → z ≤ x^j * y v) ∧
                  (∀ i v w, B i v w → (p v).eval (s i) = (p w).eval (s i))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    constructor
    · intro v j hn
      by_cases h : (a v).coeff j = 0
      · apply hb.1 v j
        simpa [h] using hn
      · exact ha.1 v j h
    · intro i v w h
      simp [ha.2 i v w h,hb.2 i v w h]
  smul_mem' := by
    intro r a ha
    constructor
    · intro v j hn
      apply ha.1 v j
      intro h
      simp [h] at hn
    · intro i v w h
      simp [← Polynomial.C_mul', ha.2 i v w h]
end F6.Space
