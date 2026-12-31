import Finish23
import Conic21
import One22
open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24
variable {I X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def pairedEval24 (x : I → X) (y : I → Y) :
    (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := f (x i) (y i)
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

def restrict24 (b : Pair23) (S : Submodule ℝ Space23) :
    S →ₗ[ℝ] Module.Dual ℝ S := (b.toLinearMap.comp S.subtype).compl₂ S.subtype

end F24
