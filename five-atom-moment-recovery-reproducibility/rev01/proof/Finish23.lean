import Finish23Target
import Twin23
import Reduction23
import Match23
import Small23
open Module LinearMap F18 F19 F20 F21 F22
noncomputable section
namespace F23

theorem pullBound23 {V E : Type} [Fintype V] [Fintype E]
    (b : (E → ℝ) ≃ₗ[ℝ] ((E → ℝ) →ₗ[ℝ] ℝ)) (A : RMap V E) :
    finrank ℝ (range (pull23 b A)) ≤ finrank ℝ (range A) := by
  let f := (dualMap A).comp b.toLinearMap
  change finrank ℝ (range (f.comp A)) ≤ _
  rw [range_comp]
  exact Submodule.finrank_map_le _ _

set_option maxHeartbeats 1000000 in
theorem finishClaim : FinishClaim := by
  intro k hk
  obtain ⟨upper,lower⟩ := reductionClaim k hk
  refine ⟨?_,lower⟩
  intro terminal
  suffices flat : flatEight23 k from ⟨flat,upper flat⟩
  intro H hi C c b hb null
  have pos : 0 < k := by omega
  obtain ⟨J,_,g⟩ := twinClaim pos H hi
  obtain ⟨A,B,twin⟩ := g C c
  have a := twin.2.2.2.1.2.2.2
  let original : DecidableEq Slots23 := inferInstance
  letI other : DecidableEq Slots23 := fun x y => Classical.propDecidable (x=y)
  have ratB : ∀ i j : Slots23, ∃ r : ℚ, b (Pi.single i 1) (Pi.single j 1) = (r : ℝ) := by
    rw [show other = original from Subsingleton.elim _ _]
    exact hb.2.2
  have alg : ∀ j l, IsAlgebraic ℚ (b (Pi.single j 1) (Pi.single l 1)) := by
    intro j l
    obtain ⟨q,hq⟩ := ratB j l
    rw [hq]
    exact isAlgebraic_algebraMap q
  apply a.2.2.2.2.2.2.1 b.toLinearMap alg
  by_contra nz
  have rank := matchClaim C H J A B twin b ratB
  obtain ⟨_,r,form⟩ := twin.2.2.2.2.2.2.2.2 b null
  have size : finrank ℝ Space23 = 8 := by simp [Space23,Slots23]
  have par : finrank ℝ (range A) = 4 →
      Even (finrank ℝ (tangent22 C (range A))) ∧
      finrank ℝ (tangent22 C (range A)) ≠ 7 ∧ finrank ℝ (tangent22 C (range A)) ≠ 9 := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := form (by rw [h,size])
    refine ⟨ev,?_⟩
    obtain ⟨m,hm⟩ := ev
    omega
  have high := pullBound23 b A
  have low := smallClaim pos H hi (pull23 b A) (fun v w => hb.2.1 _ _)
    (fun i => null i _ _ (a.1 i) (a.1 i)) nz
  apply terminal H J hi C c b hb null A B twin rank par
  rw [size] at r
  omega
end F23
