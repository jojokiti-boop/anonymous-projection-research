import Data25
import PairPlane25
import Ruling25
import Upper25
import Finish25Target
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

set_option maxHeartbeats 1200000 in
theorem planeClaim : PlaneClaim := by
  intro k hk H J hi C c b hb null A B twin r s D _ _ pair slot
  obtain ⟨q,t,R,sx,sy,link,_,endos⟩ :=
    dataClaim k hk H J hi C c b hb null A B twin pair.1 pair.2
  obtain ⟨i,hi'⟩ := slot
  rw [sliceDim25] at hi'
  have e := le_antisymm (sx.small i) hi'
  obtain ⟨u,v,du,dv,dis⟩ := pairPlaneClaim hk _ _ _ _ q t R sx sy link ⟨i,e⟩
  obtain ⟨P,tg,stable,lo⟩ := rulingClaim _ _ q sx u v du dv dis
  have up := upperClaim hk _ _ _ _ q t R sx sy link u v du dv dis
  have lt := endos P tg stable
  omega

theorem terminalClaim : TerminalClaim := by
  intro k hk
  exact (F24.reduceClaim k hk).mpr ((F24.reducePlaneClaim k hk).mpr (planeClaim k hk))

theorem finishClaim : FinishClaim := by
  intro k hk
  obtain ⟨u,l⟩ := F23.finishClaim k hk
  exact ⟨u (terminalClaim k hk),l⟩

end F25
