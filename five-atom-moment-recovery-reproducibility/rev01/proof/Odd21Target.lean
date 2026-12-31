import Inc

noncomputable section
open Module LinearMap F18 F19
namespace F21

/-- Maps into the common annihilator whose individual slot equations
are solvable by vectors in V. No form or chosen lift enters the definition. -/
def feasible21 {K V E W I : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] (C : I → E →ₗ[K] W) (H : I → V)
    (A : V →ₗ[K] E) (w : I → W →ₗ[K] K) : Submodule K (V →ₗ[K] E) where
  carrier := {Y | (∀ v i, w i (C i (Y v)) = 0) ∧
                    ∀ i, C i (Y (H i)) ∈ range ((C i).comp A)}
  zero_mem' := by simp; intro i; exact ⟨0,by simp⟩
  add_mem' := by
    intro Y Z h g
    exact ⟨fun v i => by simp [h.1 v i,g.1 v i],
      fun i => by simpa only [add_apply,map_add] using Submodule.add_mem _ (h.2 i) (g.2 i)⟩
  smul_mem' := by
    intro a Y h
    exact ⟨fun v i => by simp [h.1 v i],
      fun i => by simpa only [smul_apply,map_smul] using Submodule.smul_mem _ a (h.2 i)⟩

/-- Exact alternating rank from slot data, with the balanced case
giving even incidence nullity and excluding nullity one. -/
def OddClaim : Prop :=
  ∀ {K V E W I : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I]
    (C : I → E →ₗ[K] W) (H : I → V),
    (∀ R : I → V, finrank K (range (incidence C R)) ≤ finrank K (range (incidence C H))) →
    ∀ (A : V →ₗ[K] E) (w : I → W →ₗ[K] K),
    (∀ i, C i (A (H i)) = 0) →
    (∀ B : V →ₗ[K] E, ∑ i, w i (C i (B (H i))) = 0) →
    let n := finrank K (ker (incidence C H))
    let t := finrank K (feasible21 C H A w) + ∑ i, finrank K (ker ((C i).comp A))
    ∃ Ω : (I → V) →ₗ[K] (I → V) →ₗ[K] K,
      (∀ F, Ω F F = 0) ∧
      (∀ F, F ∈ ker Ω ↔ ∃ Y ∈ feasible21 C H A w, incidence C H Y = incidence C F A) ∧
      Even (finrank K (range Ω)) ∧
      finrank K (range Ω) + t = finrank K (I → V) + n ∧
      (t = finrank K (I → V) → Even n ∧ n ≠ 1)
end F21
