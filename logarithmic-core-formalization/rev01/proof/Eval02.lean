import Space
import Mobility
import Assembly
noncomputable section
namespace F6.Space
open Module Polynomial Finset
variable {K ι : Type} [Field K] {m k : ℕ}
variable {x z : ℝ} {y : ι → ℝ} {s : Fin m → K} {B : Fin m → ι → ι → Prop}

def ev (y : ι → ℝ) (x z : ℝ) (s : Fin m → K) (B : Fin m → ι → ι → Prop)
    (i : Fin m) (J : Finset ι) : F y x z s B →ₗ[K] (J → K) where
  toFun p v := (p.val v).eval (s i)
  map_add' p q := by ext; simp
  map_smul' r p := by ext; simp [smul_eq_C_mul]

end F6.Space
