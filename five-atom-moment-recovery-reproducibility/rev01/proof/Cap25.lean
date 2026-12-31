import Orth25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

variable {X I V E W B : Type}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

theorem actionPerp25 (q : X ≃ₗ[ℝ] Dual ℝ X) (L : Submodule ℝ X)
    (dim : finrank ℝ X = 4) (iso : ∀ x ∈ L, ∀ y ∈ L, q x y = 0)
    (f : X →ₗ[ℝ] X) (x : X) (tang : finrank ℝ L = 1 → q (f x) x = 0)
    (stable : finrank ℝ L = 2 → ∀ a ∈ L, f a ∈ L)
    (hx : x ∈ L) : f x ∈ perp25 q L := by
  by_cases h : finrank ℝ L = 2
  · exact (memPerp25 q L _).mpr (iso _ (stable h x hx))
  by_cases z : x = 0
  · rw [z,map_zero]; exact Submodule.zero_mem _
  have sm := small25 q L dim iso
  have eq : Submodule.span ℝ ({x} : Set X) = L := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [finrank_span_singleton z]
    omega
  apply (memPerp25 _ _ _).mpr
  intro y hy
  rw [← eq] at hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have dl : finrank ℝ L = 1 := by rw [← eq,finrank_span_singleton z]
  rw [map_smul,tang dl,smul_zero]

/-- Rank of a product map bounded by the sum of its coordinate ranks.
The kernel is injected into the original solution space via the lift. -/
theorem kernelCost25 [Fintype I] [FiniteDimensional ℝ W] (R : B →ₗ[ℝ] V)
    (inj : Function.Injective R) (p : V →ₗ[ℝ] (I → W)) :
    finrank ℝ B ≤ finrank ℝ (ker p) +
      ∑ i, finrank ℝ (range ((proj i).comp (p.comp R))) := by
  let f := p.comp R
  let G := fun i => range ((proj i).comp f)
  have sub : (ker f).map R ≤ ker p := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have kr := Submodule.finrank_mono sub
  have ix : Function.Injective (R.comp (ker f).subtype) := inj.comp (ker f).subtype_injective
  have eq := finrank_range_of_inj ix
  rw [range_comp,Submodule.range_subtype] at eq
  rw [eq] at kr
  let g : (∀ i, G i) →ₗ[ℝ] (I → W) :=
    { toFun x i := (x i).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ig : Function.Injective g := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have inc : range f ≤ range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun i => ⟨f x i,x,rfl⟩,rfl⟩
  have rg := Submodule.finrank_mono inc
  rw [finrank_range_of_inj ig, finrank_pi_fintype] at rg
  rw [← f.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add kr rg
end F25
