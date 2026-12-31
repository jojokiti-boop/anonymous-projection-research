import Generic23Target
open Module LinearMap F18 F19 F22
open scoped Classical
noncomputable section
namespace F23
section
variable {V E : Type} [Fintype V]
private def unpack : (V × E → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x := {
    toFun := fun v => ∑ i, v i • (fun e => x (i,e))
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  map_add' := by
    intros; apply LinearMap.ext; intro v; funext l
    simp [Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros; apply LinearMap.ext; intro v; funext l
    simp [Finset.sum_apply,Finset.mul_sum,mul_left_comm]
private theorem coord (x : V × E → ℝ) (v : V) (e : E) :
    unpack x (Pi.single v 1) e = x (v,e) := by
  simp [unpack,Finset.sum_apply,Pi.single_apply,ite_apply]
private theorem elementary [DecidableEq (V × E)] (v : V) (e : E) (h : V → ℝ) :
    unpack (Pi.single (v,e) 1) h = h v • (Pi.single e 1 : E → ℝ) := by
  funext j
  simp [unpack,Finset.sum_apply,Pi.single_apply,Prod.mk.injEq,ite_and,mul_ite]
private theorem onto :
    Function.Surjective (unpack (V := V) (E := E)) := by
  intro A
  refine ⟨fun p => A (Pi.single p.1 1) p.2,?_⟩
  apply LinearMap.ext
  intro v
  have ex : (∑ i, v i • (Pi.single i 1 : V → ℝ)) = v := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply,mul_ite]
  conv_rhs => rw [← ex]
  rw [map_sum]
  simp only [map_smul]
  rfl
end

/-- The proof follows Apply22, retaining the span equality returned by
profileClaim and converting it back to coordinates of linear maps. -/
theorem genericClaim : GenericClaim := by
  intro I V E W _ _ _ _ C c H hi
  letI : DecidableEq (V × E) := Classical.typeDecidableEq _
  let R := LinearEquiv.curry ℝ ℝ I W
  let L (a : I × V → ℝ) := R.symm.toLinearMap.comp ((incidence C (Function.curry a)).comp unpack)
  have eq (J : I → V → ℝ) : finrank ℝ (range (L (Function.uncurry J))) =
      finrank ℝ (range (incidence C J)) := by
    unfold L
    rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr onto),
      LinearEquiv.finrank_map_eq]
    rfl
  have mp : matPoly22 L := by
    rintro ⟨v,e⟩ ⟨i,w⟩
    obtain ⟨q,hq⟩ := c i e w
    refine ⟨MvPolynomial.X (i,v) * MvPolynomial.C q,?_⟩
    intro a
    change C i (unpack (Pi.single (v,e) 1) (Function.curry a i)) w = _
    rw [elementary,map_smul,Pi.smul_apply,hq]
    simp [val22,Function.curry]
  obtain ⟨ma,G,gp,ga,gu⟩ := profileClaim L mp (Function.uncurry H) hi
  refine ⟨fun J => ?_,G,gp,?_,?_⟩
  · rw [← eq, ← eq]; exact ma _
  · intro X hX
    obtain ⟨z,rfl⟩ := onto X
    have hz : z ∈ ker (L (Function.uncurry H)) := by
      have h : incidence C H (unpack z) = 0 := funext hX
      change R.symm (incidence C H (unpack z)) = 0
      rw [h,map_zero]
    rw [← ga] at hz
    obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    refine ⟨t,?_⟩
    intro v e
    rw [coord]
    exact congrFun ht.symm (v,e)
  intro t it
  let x := eval22 G (Function.uncurry H) t
  obtain ⟨hx,rd⟩ := gu t it
  have ic : incidence C H (unpack x) = 0 := by
    apply R.symm.injective
    rw [map_zero]
    exact hx
  have sol (i) : C i (unpack x (H i)) = 0 := congrFun ic i
  have pr : profile22 C (unpack x) := by
    intro S top Y hy
    obtain ⟨z,rfl⟩ := onto Y
    have mz : top22 L (Function.uncurry S) := by
      intro a
      have h := top (Function.curry a)
      rw [← eq, ← eq] at h
      exact h
    have hz : z ∈ ker (L (Function.uncurry S)) := by
      have h : incidence C S (unpack z) = 0 := funext hy
      change R.symm (incidence C S (unpack z)) = 0
      rw [h,map_zero]
    constructor
    · apply rd unpack _ _ mz z hz
      rintro ⟨v,e⟩ j l
      rw [elementary]
      refine ⟨((Pi.single j 1 : V → ℚ) v) * ((Pi.single e 1 : E → ℚ) l),?_⟩
      by_cases h : v = j <;> by_cases g : l = e <;> simp [Pi.single_apply,h,g]
    · intro i
      apply rd (((C i).compRight ℝ).comp unpack) _ _ mz z hz
      rintro ⟨v,e⟩ j l
      obtain ⟨q,hq⟩ := c i e l
      refine ⟨((Pi.single j 1 : V → ℚ) v) * q,?_⟩
      change C i (unpack (Pi.single (v,e) 1) (Pi.single j 1)) l = _
      rw [elementary,map_smul,Pi.smul_apply,hq]
      by_cases h : v = j <;> simp [Pi.single_apply,h]
  refine ⟨unpack x,coord x,sol,pr,?_⟩
  intro U _ _ J B b rel sp ann r
  exact galeMergeClaim C H (fun S => by rw [← eq,← eq];exact ma _) (unpack x) J B b rel sp sol ann r pr
end F23
