import Opposite23Target
import Free23
import Detect23

noncomputable section
open Module LinearMap F21

namespace F23
variable {k : ℕ}

/-- With the right block of J equal to the left basis of H, killing
J forces a derivation to kill H. Differentiate coordinate pairings
first. The later basis test does not differentiate the basis itself. -/
private theorem oppKill (H J : Fin (2*k) → Fin k → ℝ)
    (e : Basis (Fin k) ℝ (Fin k → ℝ))
    (hl : ∀ j, H (arrayLeft21 j) = e j) (hr : ∀ j, J (arrayRight21 j) = e j)
    (orth : ∀ q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, q (H i) (J i) = 0)
    (d : Derivation ℚ ℝ ℝ) (hd : ∀ i a, d (J i a) = 0) (i : Fin (2*k)) (a : Fin k) :
    d (H i a) = 0 := by
  have left (j) : d (H (arrayLeft21 j) a) = 0 := by rw [hl, ← hr, hd]
  have rel : ∑ t, d (H t a) • J t = 0 := by
    funext b
    let pa : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
    let pb : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj b
    have scalar : ∑ t, H t a * J t b = 0 := orth (pa.smulRight pb)
    have diff := congrArg d scalar
    simp only [map_sum, map_zero, d.leibniz, hd, mul_zero, zero_add, smul_eq_mul] at diff
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using diff
  rw [← (finCongr (two_mul k)).symm.sum_comp (fun t => d (H t a) • J t),
    Fin.sum_univ_add] at rel
  change ∑ j, d (H (arrayLeft21 j) a) • J (arrayLeft21 j) +
    ∑ j, d (H (arrayRight21 j) a) • J (arrayRight21 j) = 0 at rel
  simp only [left, zero_smul, Finset.sum_const_zero, zero_add, hr] at rel
  have right := Fintype.linearIndependent_iff.mp e.linearIndependent
    (fun j => d (H (arrayRight21 j) a)) rel
  obtain ⟨t, rfl⟩ := (finCongr (two_mul k)).symm.surjective i
  exact Fin.addCases (m := k) (n := k)
    (motive := fun z => d (H ((finCongr (two_mul k)).symm z) a) = 0) left right t

/-- Pull back the evaluations on J along a linear section of the evaluations
on H. The resulting square map is injective by kernel containment. -/
private theorem oppOnto {D : Type} [Fintype D] (x y : D → ℝ)
    (hx : Function.Injective (F22.val22 x))
    (hk : ∀ d : Derivation ℚ ℝ ℝ, (∀ j, d (y j) = 0) → ∀ j, d (x j) = 0) :
    ∀ v : D → ℝ, ∃ d : Derivation ℚ ℝ ℝ, ∀ j, d (y j) = v j := by
  let u := evalD23 ℚ x
  let w := evalD23 ℚ y
  have hu : Function.Surjective u := by
    intro v
    obtain ⟨d, hd⟩ := prescribeClaim x (algebraic23 _ hx) v
    exact ⟨d, funext hd⟩
  obtain ⟨s, hs⟩ := u.exists_rightInverse_of_surjective (range_eq_top.mpr hu)
  have inj : Function.Injective (w.comp s) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hz : u (s v) = 0 := funext (hk (s v) (fun j => congrFun hv j))
    exact (show u (s v) = v from DFunLike.congr_fun hs v).symm.trans hz
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
  intro v
  obtain ⟨z, hz⟩ := sur v
  exact ⟨s z, fun j => congrFun hz j⟩

/-- If H = [C | C L], use J = [−C Lᵀ | C]. This restores the missing
independent block of the normalized partner without changing its span
or the orthogonality relation. -/
theorem oppositeClaim : OppositeClaim := by
  intro k hk H hi
  obtain ⟨e, col, gj⟩ := galeArrayClaim hk H hi
  let P := normalizedGale21 H e
  let J (i) := e.equivFun.symm (P i)
  have hr (j) : J (arrayRight21 j) = e j := by
    change e.equivFun.symm (normalizedGale21 H e (arrayRight21 j)) = _
    rw [gj.1, Basis.equivFun_symm_single]
  have orth (q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ) :
      ∑ i, q (H i) (J i) = 0 :=
    gj.2.1 (q.flip.comp e.equivFun.symm.toLinearMap).flip
  refine ⟨J,?_,orth,?_⟩
  · apply detectClaim (Function.uncurry J)
    apply oppOnto (Function.uncurry H) _ hi
    intro d hd z
    exact oppKill H J e (fun j => (col j).symm) hr orth d (fun i a => hd (i,a)) z.1 z.2
  · apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨arrayRight21 a, hr a⟩

end F23
