import Local25Target
import Cap25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

private theorem sumProd25 {U V : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    finrank ℝ (U × V) = finrank ℝ U + finrank ℝ V := by rw [finrank_prod]

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem localClaim : LocalClaim := by
  intro I V E W _ _ _ _ _ _ _ _ _ _ A h C b q eq nul sol dim L D d n z bal H tg stab
  let S := range A
  let G := tangent22 C S
  obtain ⟨j,hj,perp⟩ := orthSection25 S b q eq
  let R : (H × G) →ₗ[ℝ] (V →ₗ[ℝ] E) :=
    { toFun p := (S.subtype.comp p.1.val + j.comp p.2.val).comp A.rangeRestrict
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro a
        let x := A.rangeRestrict a
        change (u.1.val x).val + (v.1.val x).val + j (u.2.val x + v.2.val x) =
          (u.1.val x).val + j (u.2.val x) + ((v.1.val x).val + j (v.2.val x))
        rw [map_add]
        abel
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro a
        let x := A.rangeRestrict a
        change c • (u.1.val x).val + j (c • u.2.val x) = c • ((u.1.val x).val + j (u.2.val x))
        rw [map_smul,smul_add] }
  have inj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f,g⟩ hz
    have all (x : S) : (f.val x).val + j (g.val x) = 0 := by
      obtain ⟨v,rfl⟩ := F24.ontoRange24 A x
      exact LinearMap.congr_fun hz v
    have gz : g = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have h' := congrArg S.mkQ (all x)
      have z : S.mkQ (f.val x).val = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (f.val x).property
      rw [map_add,hj,z,zero_add,map_zero] at h'
      exact h'
    subst g
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x => Subtype.ext ?_)) rfl
    have h' := all x
    change (f.val x).val + j 0 = 0 at h'
    rw [map_zero, add_zero] at h'
    exact h'
  have iso (i) : ∀ x ∈ L i, ∀ y ∈ L i, q x y = 0 := by
    intro x hx y hy
    rw [eq]
    exact nul i _ _ hx hy
  let F := (incidence C h).comp R
  have cost (i : I) :
      finrank ℝ (range ((proj i).comp F)) ≤ if finrank ℝ (L i) = 1 then 2 else 0 := by
    let x := A.rangeRestrict (h i)
    have hx : x ∈ L i := sol i
    by_cases zx : x = 0
    · have zero : (proj i).comp F = 0 := by
        apply LinearMap.ext
        intro p
        change C i ((S.subtype.comp p.1.val + j.comp p.2.val) x) = 0
        rw [zx,map_zero,map_zero]
      rw [zero,range_zero,finrank_bot]
      exact Nat.zero_le _
    let P := perp25 q (L i)
    let c := (C i).comp S.subtype
    have incl : range ((proj i).comp F) ≤ P.map c := by
      rintro _ ⟨⟨f,g⟩,rfl⟩
      obtain ⟨w,hw,ew⟩ := g.property i x (sol i)
      have fw := actionPerp25 q (L i) dim (iso i) f.val x (tg f f.property i)
        (stab f f.property i) hx
      have hS : j (g.val x) - w ∈ S := by
        apply (Submodule.Quotient.mk_eq_zero S).mp
        change S.mkQ (j (g.val x) - w) = 0
        rw [map_sub,hj,ew,sub_self]
      let y : S := ⟨_, hS⟩
      have hy : y ∈ P := by
        apply (memPerp25 _ _ _).mpr
        intro u hu
        rw [eq]
        change b (j (g.val x) - w) u.val = 0
        rw [map_sub,sub_apply,perp _ _ u.property,nul i w u.val hw hu,sub_self]
      refine ⟨f.val x + y, P.add_mem fw hy,?_⟩
      change C i ((f.val x).val + (j (g.val x) - w)) = C i ((f.val x).val + j (g.val x))
      rw [← add_sub_assoc,map_sub,mem_ker.mp hw,sub_zero]
    refine (Submodule.finrank_mono incl).trans ?_
    have bound := cutPerp25 q c (L i) rfl (iso i)
    have pos : 0 < finrank ℝ (L i) := finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨x,hx,zx⟩))
    unfold P
    split <;> omega
  have count := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cost i)
  have tw : ∑ i, (if finrank ℝ (L i) = 1 then 2 else 0 : ℕ) = 2*n := by
    rw [← Finset.sum_filter]
    simp [n,mul_comm]
  rw [tw] at count
  have main := kernelCost25 (B := ↥H × ↥G) (V := V →ₗ[ℝ] E) (W := W) (I := I) R inj (incidence C h)
  rw [sumProd25] at main
  have tot : finrank ℝ H + D ≤ d + 2*n := main.trans (Nat.add_le_add_left count _)
  omega

theorem symmetryClaim : SymmetryClaim := by
  intro I V E W _ _ _ _ _ _ _ _ _ _ A h C b q eq nul sol dim L D d n z bal H tg stab
  apply localClaim A h C b q eq nul sol dim bal H _ stab
  intro f hf i _
  exact tg f hf _ ((eq _ _).trans (nul i _ _ (sol i) (sol i)))

end F25
