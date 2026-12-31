import Short24
import SpanRank24
import Finish24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

private theorem threshold (k D R d l : ℕ) (ev : Even D) (hd : 0 < d)
    (bal : D + k*4 + l = 2*k*4 + d) (le : l ≤ 2*k)
    (upper : D + R ≤ 16) (base : 4 ≤ R) (short : k ≤ 5 → 15 ≤ R + 2*k) : False := by
  obtain ⟨n,hn⟩ := ev
  have := short (by omega)
  omega

set_option maxHeartbeats 800000 in
theorem hasPlaneClaim : HasPlaneClaim := by
  intro k hk H J hi C _ b _ null A B twin da
  by_contra! thin
  let S := range A
  let T := range B
  let x := fun i => A.rangeRestrict (H i)
  let y := fun i => B.rangeRestrict (J i)
  let a := fun i => finrank ℝ (S ⊓ ker (C i) : Submodule ℝ Space23)
  let D := finrank ℝ (tangent22 C S)
  let d := finrank ℝ (ker (incidence C H))
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have db : finrank ℝ T = 4 := twin.2.2.2.2.2.1.symm.trans da
  obtain ⟨ortho,_,form⟩ := twin.2.2.2.2.2.2.2.2 b null
  have orth : ∀ u ∈ S, ∀ v ∈ T, b u v = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ortho A ia.1 u v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := form (by rw [da]; simp [Slots23])
  have nz : A ≠ 0 := by
    intro az
    rw [az,range_zero,finrank_bot] at da
    contradiction
  have hd : 0 < d := by
    apply (finrank_pos_iff (R := ℝ) (M := ker (incidence C H))).mpr
    apply Submodule.nontrivial_iff_ne_bot.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨A,mem_ker.mpr (funext ia.1),nz⟩
  have bal := ia.2.2.2.2.1
  rw [finrank_pi,Fintype.card_fin,Fintype.card_fin,da] at bal
  have le : ∑ i, a i ≤ 2*k := by
    calc
      _ ≤ ∑ _i : Fin (2*k), 1 := Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (thin i))
      _ = _ := by simp
  have upper := slotBoundClaim C S T b da db orth null (fun i => i) x y ia.1 ib.1
  have ha := sparkArrayClaim H hi
  have hb := sparkArrayClaim J twin.1
  exact threshold k D (finrank ℝ (range (pairedEval24 x y))) d (∑ i,a i) ev hd bal le
    upper (spanRankClaim hk H J ha hb A B da db) (fun h => shortRankClaim hk h H J ha hb A B da db)

theorem reducePlaneClaim : ReducePlaneClaim := by
  intro k hk
  constructor
  · intro t H J hi C c b hb null A B twin r s D hs par pair _
    exact t H J hi C c b hb null A B twin hs par pair
  · intro t H J hi C c b hb null A B twin r s D hs par pair
    exact t H J hi C c b hb null A B twin hs par pair
      (hasPlaneClaim k hk H J hi C c b hb null A B twin pair.1)

theorem finishPlaneClaim : FinishPlaneClaim := by
  intro k hk
  obtain ⟨u,l⟩ := F24.finishClaim k hk
  exact ⟨fun t => u ((reducePlaneClaim k hk).mpr t),l⟩

end F24
