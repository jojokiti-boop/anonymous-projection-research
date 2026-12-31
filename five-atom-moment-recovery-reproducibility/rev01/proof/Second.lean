import SecondTarget
open LinearMap Module
namespace F19

variable {K X W : Type} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Append a single column that is redundant for every finite parameter.
The first pencil lemma forces this column into the image at infinity. -/
theorem pencilInfinity (P Q : X →ₗ[K] W)
    (hm : ∀ t : K, finrank K (range (t • P - Q)) ≤ finrank K (range P))
    (w : W) (hw : ∀ t : K, w ∈ range (t • P - Q)) : w ∈ range P := by
  let A := P.comp (LinearMap.fst K X K)
  let B := Q.coprod ((LinearMap.id : K →ₗ[K] K).smulRight w)
  have ra : range A = range P := by
    apply le_antisymm
    · rintro _ ⟨⟨x,_⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨(x,0),rfl⟩
  have r (t : K) : range (t • A - B) ≤ range (t • P - Q) := by
    rintro _ ⟨⟨x,c⟩,rfl⟩
    change t • P x - (Q x + c • w) ∈ range (t • P - Q)
    rw [← sub_sub]
    exact Submodule.sub_mem _ (show (t • P - Q) x ∈ range (t • P - Q) from
      mem_range_self _ _) (Submodule.smul_mem _ c (hw t))
  have bound (t : K) : finrank K (range (t • A - B)) ≤ finrank K (range A) := by
    rw [ra]
    exact (Submodule.finrank_mono (r t)).trans (hm t)
  have h := F18.pencilClaim A B bound (0,1) (show P 0 = 0 from map_zero P)
  rw [ra] at h
  change Q 0 + (1 : K) • w ∈ range P at h
  simpa using h

omit [Infinite K] [FiniteDimensional K W] in
/-- The common image condition is inherited by any next lift. -/
theorem pencilStep (P Q : X →ₗ[K] W) (y : X)
    (hy : ∀ t : K, P y ∈ range (t • P - Q)) :
    ∀ t : K, Q y ∈ range (t • P - Q) := by
  intro t
  have h := Submodule.sub_mem _ (Submodule.smul_mem _ t (hy t))
    (mem_range_self (t • P - Q) y)
  simpa only [sub_apply,smul_apply,sub_sub_cancel] using h

theorem secondClaim : SecondClaim := by
  intro K X W _ _ _ _ _ _ _ P Q hm x y hx hy
  apply pencilInfinity P Q hm
  apply pencilStep
  rw [hy]
  apply pencilStep
  intro t
  rw [hx]
  exact Submodule.zero_mem _

end F19
