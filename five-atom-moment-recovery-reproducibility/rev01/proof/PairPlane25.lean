import Flag25
import ProjPlane25
import CostPlane25
open Module LinearMap F24
open scoped Classical
noncomputable section
namespace F25

variable {k : ℕ} {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  {x : Fin (2*k) → X} {y : Fin (2*k) → Y}
  {L : Fin (2*k) → Submodule ℝ X} {M : Fin (2*k) → Submodule ℝ Y}
  {q : X ≃ₗ[ℝ] Dual ℝ X} {t : Y ≃ₗ[ℝ] Dual ℝ Y}
  {D : Submodule ℝ (X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)}

private theorem quotient25 (sx : Side25 k x L q) (sy : Side25 k y M t)
    (U : Submodule ℝ X) (du : finrank ℝ U < 4) :
    7 ≤ finrank ℝ (range (pairedEval24 (U.mkQ ∘ x) y)) + finrank ℝ U := by
  have h := U.finrank_quotient_add_finrank
  rw [sx.dim] at h
  have a := projectClaim x y L M q t sx sy U.mkQ (LinearMap.id : Y →ₗ[ℝ] Y)
    U.mkQ_surjective Function.surjective_id (by omega) (by rw [sy.dim]; decide)
  rw [sy.dim] at a
  change finrank ℝ (X ⧸ U) + 4 ≤ finrank ℝ (range (pairedEval24 (U.mkQ ∘ x) y)) + 1 at a
  omega

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- Each slot counts once, with a second contribution possible only
above U. This upper count does not require zero slots to be absent. -/
private theorem planeMass25 (sx : Side25 k x L q) (link : Link25 k x y L M D)
    (U : Submodule ℝ X) (cover : ∀ i, finrank ℝ (L i) = 2 → L i ≤ U) :
    2*k + 1 ≤ finrank ℝ D + (Finset.univ.filter (fun i => x i ∈ U)).card := by
  have upper : ∑ i, finrank ℝ (L i) ≤ 2*k + (Finset.univ.filter (fun i => x i ∈ U)).card := by
    calc
      _ ≤ ∑ i : Fin (2*k), (1 + if x i ∈ U then 1 else 0 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        have := sx.small i
        split_ifs with hi
        · omega
        · have ne : finrank ℝ (L i) ≠ 2 := fun e => hi (cover i e (sx.mem i))
          omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have := link.low
  omega

private theorem meetPositive25 (U W : Submodule ℝ X) (h : ¬ Disjoint U W) :
    0 < finrank ℝ (U ⊓ W : Submodule ℝ X) :=
  Nat.pos_of_ne_zero (fun eq => h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp eq)))

private theorem meetLine25 (U W : Submodule ℝ X) (du : finrank ℝ U = 2)
    (dw : finrank ℝ W = 2) (ne : U ≠ W) (h : ¬ Disjoint U W) :
    finrank ℝ (U ⊓ W : Submodule ℝ X) = 1 := by
  have pos := meetPositive25 U W h
  by_contra hn
  have eq : U ⊓ W = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have ew : U ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact ne (eq.symm.trans ew)

/-- A plane meeting U and W cannot leave their three-space. Otherwise
its two intersections coincide and their common nonzero vector is
orthogonal to the whole ambient space. -/
private theorem allInside25 (sx : Side25 k x L q) (u v : Fin (2*k))
    (dh : finrank ℝ (L u ⊔ L v : Submodule ℝ X) = 3)
    (i : Fin (2*k)) (di : finrank ℝ (L i) = 2)
    (mu : ¬ Disjoint (L i) (L u)) (mv : ¬ Disjoint (L i) (L v)) :
    L i ≤ L u ⊔ L v := by
  let H : Submodule ℝ X := L u ⊔ L v
  let K : Submodule ℝ X := L i ⊓ H
  by_contra escape
  have small : finrank ℝ K < 2 := by
    by_contra! big
    have e : K = L i := Submodule.eq_of_le_of_finrank_le inf_le_left (di.le.trans big)
    exact escape (e ▸ (show K ≤ H from inf_le_right))
  have eu : L i ⊓ L u = K := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_left _ le_sup_left) (by have := meetPositive25 _ _ mu; omega)
  have ev : L i ⊓ L v = K := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_left _ le_sup_right) (by have := meetPositive25 _ _ mv; omega)
  obtain ⟨w,hw,nw⟩ := (Submodule.ne_bot_iff _).mp (mt disjoint_iff.mpr mu)
  have wv : w ∈ L i ⊓ L v := (eu.trans ev.symm) ▸ hw
  have nz : q w ≠ 0 := fun e => nw (q.injective (e.trans (map_zero q).symm))
  have proper := Submodule.finrank_lt (show ker (q w) ≠ ⊤ from fun e => nz (ker_eq_top.mp e))
  rw [sx.dim] at proper
  have le (j) (hj : w ∈ L j) : L j ≤ ker (q w) :=
    fun _ hz => mem_ker.mpr (sx.nul j w hj _ hz)
  have eq : L u ⊔ L v = ker (q w) := Submodule.eq_of_le_of_finrank_le
    (sup_le (le u hw.2) (le v wv.2)) (by omega)
  exact escape (eq.symm ▸ le i hw.1)

set_option maxHeartbeats 800000 in
theorem onePlaneClaim : OnePlaneClaim := by
  intro k X Y _ _ _ _ _ _ hk x y L M q t D sx sy link u du all
  have mass := planeMass25 sx link (L u) (fun i hi => (all i hi).le)
  have upper := costOne25 sx sy link u du
  have base := quotient25 sx sy (L u) (by omega)
  have bound := sx.few (L u) (by omega)
  obtain ⟨n,hn⟩ := link.even
  omega

set_option maxHeartbeats 800000 in
theorem meetPlaneClaim : MeetPlaneClaim := by
  intro k X Y _ _ _ _ _ _ hk x y L M q t D sx sy link u v du dv ne meet
  have dk := meetLine25 (L u) (L v) du dv ne (meet u v du dv)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (L u) (L v)
  have dh : finrank ℝ (L u ⊔ L v : Submodule ℝ X) = 3 := by omega
  have mass := planeMass25 sx link (L u ⊔ L v) (fun i hi =>
    allInside25 sx u v dh i hi (meet i u hi du) (meet i v hi dv))
  have upper := costMeet25 sx sy link u v du dv dk
  have base := quotient25 sx sy (L u ⊔ L v) (by omega)
  have bound := sx.few (L u ⊔ L v) (by omega)
  omega

theorem pairPlaneClaim : PairPlaneClaim := by
  intro k X Y _ _ _ _ _ _ hk x y L M q t D sx sy link somePlane
  obtain ⟨u,du⟩ := somePlane
  by_contra none
  by_cases only : ∀ i, finrank ℝ (L i) = 2 → L i = L u
  · exact onePlaneClaim hk x y L M q t D sx sy link u du only
  push Not at only
  obtain ⟨v,dv,ne⟩ := only
  exact meetPlaneClaim hk x y L M q t D sx sy link u v du dv ne.symm
    (fun i j di dj h => none ⟨i,j,di,dj,h⟩)

end F25
