import Propagate22Target
import ChartPair22
import PolyRank22
import Gale
open Module LinearMap Submodule
open scoped Classical
noncomputable section
namespace F22
variable {D I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem baseIndependent {a : D → ℝ} {t : I → ℝ}
    (hi : Function.Injective (val22 (joint22 a t))) : Function.Injective (val22 a) := by
  intro p q e
  apply MvPolynomial.rename_injective (Sum.inl : D → D ⊕ I) (fun _ _ h => Sum.inl.inj h)
  apply hi
  unfold val22
  rw [MvPolynomial.eval₂Hom_rename,MvPolynomial.eval₂Hom_rename]
  exact e

/- Substitute the polynomial generators of a two-point chart into an arbitrary
rational polynomial in the base and the unknown. -/
private theorem jointSubstitution (G : (D → ℝ) → I → I → ℝ) (hg : chart22 G)
    (p : MvPolynomial (D ⊕ I) ℚ) :
    ∃ q : MvPolynomial (D ⊕ I) ℚ, ∀ b c,
      val22 (joint22 b (eval22 G b c)) p = val22 (joint22 b c) q := by
  have coords (s : D ⊕ I) : ∃ q : MvPolynomial (D ⊕ I) ℚ, ∀ b c,
      joint22 b (eval22 G b c) s = val22 (joint22 b c) q := by
    cases s with
    | inl d =>
      exact ⟨MvPolynomial.X (Sum.inl d),fun b c => (MvPolynomial.eval₂Hom_X'
        (Rat.castHom ℝ) (joint22 b c) (Sum.inl d)).symm⟩
    | inr j =>
      have hg' (i) : ∃ p, ∀ h, G h i j = val22 h p := hg i j
      choose p hp using hg'
      refine ⟨∑ i, MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (p i),?_⟩
      intro b c
      change eval22 G b c j = _
      simp only [eval22,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp,val22,
        map_sum,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename]
      rfl
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r,fun b c => by simp [val22]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun b c => by rw [map_add,hu,hv,map_add]⟩
  | mul_X p s hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := coords s
    refine ⟨u*v,fun b c => ?_⟩
    rw [map_mul,hu,map_mul,←hv]
    unfold val22
    rw [MvPolynomial.eval₂Hom_X']

private theorem inChart (G : (D → ℝ) → I → I → ℝ) (hg : chart22 G)
    (a : D → ℝ) (t : I → ℝ) (hi : Function.Injective (val22 (joint22 a t)))
    (p : MvPolynomial (D ⊕ I) ℚ) (hp : val22 (joint22 a (eval22 G a t)) p = 0)
    (b : D → ℝ) (y : I → ℝ) (hy : y ∈ span ℝ (Set.range (G b))) :
    val22 (joint22 b y) p = 0 := by
  obtain ⟨q,hq⟩ := jointSubstitution G hg p
  have zero : q = 0 := hi (((hq a t).symm.trans hp).trans (map_zero _).symm)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  change eval22 G b v = y at hv
  rw [←hv,hq,zero,map_zero]

omit [Fintype J] in
private theorem inFibre (G : (D → ℝ) → I → I → ℝ) (a : D → ℝ) (t : I → ℝ)
    (M : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (eq : span ℝ (Set.range (G a)) = ker M) :
    eval22 G a t ∈ ker M := by
  rw [←eq]
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨t,rfl⟩

theorem propagateClaim : PropagateClaim := by
  intro D I J _ _ L hl a t hi p hp b hb y hy
  have ha := baseIndependent hi
  obtain ⟨G,hg,ga,gb⟩ := chartPairClaim L hl a b ha (polyRankClaim L hl a ha) hb
  rw [←gb] at hy
  exact inChart G hg a t hi p (hp _ (inFibre G a t _ ga)) b y hy

theorem pairGenericClaim : PairGenericClaim := by
  intro D I J _ _ L hl a t hi
  have ha := baseIndependent hi
  have top := polyRankClaim L hl a ha
  obtain ⟨G,hg,ga,_⟩ := chartPairClaim L hl a a ha top top
  refine ⟨_,inFibre G a t _ ga,?_⟩
  intro p hp
  apply propagateClaim L hl a t hi p
  rw [←ga]
  exact inChart G hg a t hi p hp a

/- A linear pencil keeps maximal rank on a cofinite set on any line with
leading coefficient of maximal rank. An exceptional scalar must be an
eigenvalue of a compression of the constant term. -/
omit [Fintype J] in
private theorem topLine (L : (D → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (a b : D → ℝ) (ha : top22 L a) :
    {s : ℝ | top22 L (s • a + b)}.Infinite := by
  let U := range (L a)
  obtain ⟨R,hr⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨S,hs⟩ := (L a).rangeRestrict.exists_rightInverse_of_surjective
    (L a).range_rangeRestrict
  have project (y : U) : R y.val = y := LinearMap.ext_iff.mp hr y
  have sec (y : U) : L a (S y) = y.val := congrArg Subtype.val (LinearMap.ext_iff.mp hs y)
  let T : Module.End ℝ U := -(R.comp ((L b).comp S))
  apply Set.Infinite.mono _ T.finite_hasEigenvalue.infinite_compl
  intro s he c
  let F : U →ₗ[ℝ] range (L (s • a + b)) := (L (s • a + b)).rangeRestrict.comp S
  have inj : Function.Injective F := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro y hy
    have e : L (s • a + b) (S y) = 0 := congrArg Subtype.val hy
    rw [map_add,map_smul,add_apply,smul_apply,sec] at e
    have ep := congrArg R e
    rw [map_add,map_smul,project,map_zero] at ep
    have te : T y = s • y := (eq_neg_of_add_eq_zero_left ep).symm
    by_contra hne
    exact he (Module.End.hasEigenvalue_of_hasEigenvector
      (x := y) ⟨Module.End.mem_eigenspace_iff.mpr te,hne⟩)
  exact (ha c).trans (LinearMap.finrank_le_finrank_of_injective inj)

omit [Fintype I] in
private theorem onLine (a b : D → ℝ) (x : I → ℝ) (p : MvPolynomial (D ⊕ I) ℚ) :
    ∃ q : Polynomial ℝ, ∀ s : ℝ,
      val22 (joint22 (s • a + b) x) p = q.eval s := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨Polynomial.C (r : ℝ),fun s => ?_⟩
    simp [val22]
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun s => by rw [map_add,hu,hv,Polynomial.eval_add]⟩
  | mul_X p j hp =>
    obtain ⟨u,hu⟩ := hp
    have hv : ∃ v : Polynomial ℝ, ∀ s : ℝ,
        joint22 (s • a + b) x j = v.eval s := by
      cases j with
      | inl d =>
        refine ⟨Polynomial.X * Polynomial.C (a d) + Polynomial.C (b d),fun s => ?_⟩
        simp [joint22]
        exact mul_comm _ _
      | inr i => exact ⟨Polynomial.C (x i),fun s => by simp [joint22]⟩
    obtain ⟨v,h⟩ := hv
    refine ⟨u*v,fun s => ?_⟩
    rw [map_mul,hu,Polynomial.eval_mul,←h]
    unfold val22
    rw [MvPolynomial.eval₂Hom_X']

theorem reversePairClaim : ReversePairClaim := by
  intro D I J _ _ L hl a t hi
  have top := polyRankClaim L hl a (baseIndependent hi)
  obtain ⟨x,hx,h⟩ := pairGenericClaim L hl a t hi
  refine ⟨x,hx,?_⟩
  intro p hp
  refine ⟨h p hp,?_⟩
  intro b hb
  obtain ⟨q,hq⟩ := onLine a b x p
  have zero : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (topLine L a b top)
    intro s hs
    change q.eval s = Polynomial.eval s 0
    rw [←hq,Polynomial.eval_zero]
    apply h p hp _ hs
    rw [mem_ker,map_add,map_smul,add_apply,smul_apply,mem_ker.mp hx,
      mem_ker.mp hb,smul_zero,add_zero]
  simpa only [zero,Polynomial.eval_zero,zero_smul,zero_add] using hq 0

end F22
