import Design25Target
import Rows25
import Pivot25
open Module MvPolynomial
noncomputable section
namespace F25

theorem designMinorClaim : DesignMinorClaim := by
  intro K _ _ _ cop k
  have keep {I : Type} [Fintype I] (h : Fin k ⊕ Fin k → Fin k → K ⊕ I)
      (locality : localRows25 h) : keeps25 h := by
    intro c J _ _ row col p hp ip L _ _ a ha M
    obtain ⟨lin,sparse⟩ := rowsClaim c h locality row col
    obtain ⟨deg,ok⟩ := pivotClaim cop M lin sparse
    refine ⟨deg,⟨fun z => Classical.byContradiction fun nz => ok nz p hp ip a ha z,?_⟩⟩
    intro zero
    have e : aeval a M.det = 0 := by rw [zero,map_zero]
    rw [AlgHom.map_det] at e
    exact e
  obtain ⟨full,inner⟩ := rowChartsClaim K k
  exact ⟨keep _ full,keep _ inner⟩

end F25
