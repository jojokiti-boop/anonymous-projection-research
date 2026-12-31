import Reduction23Target
import Extend23
open F18 F19 F20 F21 F22 LinearMap
open scoped Classical
noncomputable section
namespace F23

/-- No change of scalar field is involved in the relabelling. -/
private def block23 : Space23 ≃ₗ[ℝ] Eight where
  toEquiv := Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 4) ℝ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem singleRat23 {D : Type} [DecidableEq D] (f : Fin 4 → D) (i : D) :
    rvec ((Pi.single i 1 : D → ℝ) ∘ f) := by
  intro j
  by_cases h : f j = i
  · exact ⟨1, by rw [Function.comp_apply, h, Pi.single_eq_same, Rat.cast_one]⟩
  · exact ⟨0, by simp [h]⟩

private theorem packForm23 (p d : Form) (hp : positiveForm p) (hd : positiveForm d) :
    ∃ b : Pair23, splitRat23 b ∧ ∀ x y,
      b x y = p (block23 x).1 (block23 y).1 - d (block23 x).2 (block23 y).2 := by
  let l : Space23 →ₗ[ℝ] Four := (LinearMap.fst ℝ Four Four).comp block23.toLinearMap
  let r : Space23 →ₗ[ℝ] Four := (LinearMap.snd ℝ Four Four).comp block23.toLinearMap
  let q := p.compl₁₂ l l - d.compl₁₂ r r
  have ev (x y : Space23) :
      q x y = p (block23 x).1 (block23 y).1 - d (block23 x).2 (block23 y).2 := rfl
  have inj : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have zz (y : Eight) : p (block23 x).1 y.1 - d (block23 x).2 y.2 = 0 := by
      have eq := ev x (block23.symm y)
      rw [block23.apply_symm_apply, hx] at eq
      exact eq.symm
    apply block23.injective
    rw [map_zero]
    apply Prod.ext
    · by_contra h
      apply (hp.2.1 (block23 x).1 h).ne'
      simpa using zz ((block23 x).1, 0)
    · by_contra h
      apply (hd.2.1 (block23 x).2 h).ne'
      simpa using zz (0, (block23 x).2)
  let b : Pair23 := LinearEquiv.ofInjectiveOfFinrankEq q inj Subspace.dual_finrank_eq.symm
  refine ⟨b, ⟨⟨p, d, hp, hd, ev⟩, ?_, ?_⟩, ev⟩
  · intro x y
    change q x y = q y x
    rw [ev, ev, hp.1, hd.1]
  · intro j k
    obtain ⟨a, ha⟩ := hp.2.2 _ _ (singleRat23 Sum.inl j) (singleRat23 Sum.inl k)
    obtain ⟨c, hc⟩ := hd.2.2 _ _ (singleRat23 Sum.inr j) (singleRat23 Sum.inr k)
    exact ⟨a - c, (congrArg₂ (· - ·) ha hc).trans (Rat.cast_sub _ _).symm⟩

private theorem productEight23 {k : ℕ} (h : flatEight23 k)
    (H : Fin (2*k) → Fin k → ℝ) (hi : Function.Injective (atArray H)) : eightAt H := by
  intro p d C hp hd hc
  obtain ⟨b, hb, ev⟩ := packForm23 p d hp hd
  let C' : Fin (2*k) → RMap Slots23 Labels := fun i => (C i).comp block23.toLinearMap
  have hC : cuts22 C' := by
    letI : DecidableEq Slots23 := fun x y => Classical.propDecidable (x = y)
    intro i j l
    exact (hc i).1 (block23 (Pi.single j 1)) (singleRat23 Sum.inl j) (singleRat23 Sum.inr j) l
  have slot (i x y) (hx : C' i x = 0) (hy : C' i y = 0) : b x y = 0 := by
    rw [ev, sub_eq_zero]
    exact (hc i).2 (block23 x) (block23 y) hx hy
  intro A ha v w
  let A' := block23.symm.toLinearMap.comp A
  have ok (i) : C' i (A' (H i)) = 0 := by
    change C i (block23 (block23.symm (A (H i)))) = 0
    rw [block23.apply_symm_apply, ha]
  have eq := h H hi C' hC b hb slot A' ok v w
  rw [ev, sub_eq_zero] at eq
  simpa only [A', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using eq

theorem reductionClaim : ReductionClaim := by
  intro k hk
  refine ⟨?_, (F21.thresholdBridgeClaim k hk).2⟩
  intro flat
  have init : AlgebraicIndependent ℚ (fun _ : Empty => (0 : ℝ)) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨u, hu⟩ := extendClaim (I := Vars k (2*k)) (fun _ : Empty => (0 : ℝ)) init
  have joint : AlgebraicIndependent ℚ (joint22 (fun _ : Empty => (0 : ℝ)) u) := hu
  let H : Fin (2*k) → Fin k → ℝ := Function.curry u
  have hi : Function.Injective (atArray H) := joint.comp Sum.inr Sum.inr_injective
  exact F21.independentClaim k hk ⟨H, hi, productEight23 flat H hi⟩

end F23
