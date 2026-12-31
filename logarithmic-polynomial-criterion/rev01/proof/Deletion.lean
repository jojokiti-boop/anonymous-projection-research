import Mobility
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Independent-node deletion and finite-pattern specialization

The original coefficients may involve every node. For a fixed deletion,
one scalar-valued functional over the field of the remaining nodes
separates selected coefficient differences simultaneously.
-/
noncomputable section
namespace F6
open Module Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {F K I V : Type} [Field F] [Field K] [Algebra F K]

section Descent
variable (φ : Dual F K)

def descend (p : K[X]) : F[X] :=
  ∑ n ∈ p.support, C (φ (p.coeff n)) * X^n

theorem descend_coeff (p : K[X]) (n : ℕ) :
    (descend φ p).coeff n = φ (p.coeff n) := by
  unfold descend
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : n ∈ p.support
  · simp [h]
  · have h0 : p.coeff n = 0 := not_not.mp (fun hh => h (mem_support_iff.mpr hh))
    simp [h,h0]

theorem descend_degree (p : K[X]) : (descend φ p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [descend_coeff, coeff_eq_zero_of_natDegree_lt hn, map_zero]

theorem descend_eval (p : K[X]) (x : F) :
    (descend φ p).eval x = φ (p.eval (algebraMap F K x)) := by
  have hd := (descend_degree φ p).trans_lt (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hd,eval_eq_sum_range' (Nat.lt_succ_self p.natDegree),map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [descend_coeff, ← map_pow, mul_comm (p.coeff n), ← Algebra.smul_def, map_smul,
      smul_eq_mul,mul_comm]

/-- One functional works for all distinct pairs, even when the ambient
extension has infinite dimension. Each test uses one nonzero coefficient. -/
theorem finite_descent (F : Type) [Field F] [Infinite F] [Algebra F K] [Finite V]
    (p : V → K[X]) (hp : Function.Injective p) :
    ∃ f : Dual F K, Function.Injective (fun v => descend f (p v)) := by
  classical
  let J := {a : V × V // a.1 ≠ a.2}
  have hex (a : J) : ∃ n, (p a.val.1).coeff n ≠ (p a.val.2).coeff n :=
    not_forall.mp (fun heq => a.property (hp (Polynomial.ext heq)))
  choose n hn using hex
  let d (a : J) := (p a.val.1).coeff (n a) - (p a.val.2).coeff (n a)
  have hd (a : J) : ∃ f : Dual F K, f (d a) ≠ 0 :=
    not_forall.mp (fun h => (sub_ne_zero.mpr (hn a))
      ((Module.forall_dual_apply_eq_zero_iff F (d a)).mp h))
  obtain ⟨f,hf⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun a => Module.Dual.eval F K (d a)) hd
  refine ⟨f, ?_⟩
  intro v w hv
  by_contra hne
  let a : J := ⟨(v,w),hne⟩
  apply hf a
  change f ((p v).coeff (n a) - (p w).coeff (n a)) = 0
  rw [map_sub,← descend_coeff,← descend_coeff,sub_eq_zero]
  exact congrArg (fun r : F[X] => r.coeff (n a)) hv

theorem deletion_over (F : Type) [Field F] [Infinite F] [Algebra F K] [Finite V]
    (s : I → K) (i : I) (hi : Transcendental F (s i))
    (hs : ∀ j, j ≠ i → ∃ x : F, algebraMap F K x = s j)
    (p : V → K[X]) (hp : Function.Injective p) :
    ∃ q : V → K[X],
      (∀ v, (q v).natDegree ≤ (p v).natDegree) ∧
      (∀ j, j ≠ i → ∀ v w, (p v).eval (s j) = (p w).eval (s j) →
        (q v).eval (s j) = (q w).eval (s j)) ∧
      Function.Injective (fun v => (q v).eval (s i)) := by
  obtain ⟨f,hf⟩ := finite_descent F p hp
  refine ⟨fun v => (descend f (p v)).map (algebraMap F K),?_,?_,?_⟩
  · intro v
    exact natDegree_map_le.trans (descend_degree f _)
  · intro j hj v w he
    obtain ⟨x,hx⟩ := hs j hj
    rw [← hx] at he
    simp only [← hx,eval_map,eval₂_at_apply,descend_eval,he]
  · intro v w he
    simp only [eval_map_algebraMap] at he
    exact hf ((transcendental_iff_injective.mp hi) he)

/-- Deregister one row and separate *every* label in that row without
increasing any degree. The input polynomials are arbitrary over K. -/
theorem deletion [Infinite F] [Finite V] (s : I → K)
    (hs : AlgebraicIndependent F s) (p : V → K[X]) (hp : Function.Injective p) (i : I) :
    ∃ q : V → K[X],
      (∀ v, (q v).natDegree ≤ (p v).natDegree) ∧
      (∀ j, j ≠ i → ∀ v w, (p v).eval (s j) = (p w).eval (s j) →
        (q v).eval (s j) = (q w).eval (s j)) ∧
      Function.Injective (fun v => (q v).eval (s i)) := by
  let T : Set I := {j | j ≠ i}
  let L := IntermediateField.adjoin F (s '' T)
  have hL : Transcendental L (s i) := by
    exact (hs.transcendental_adjoin (s := T) (i := i) (by simp [T])).extendScalars L
  letI : Infinite L := Infinite.of_injective (algebraMap F L) (algebraMap F L).injective
  refine deletion_over L s i hL ?_ p hp
  intro j hj
  exact ⟨⟨s j, IntermediateField.subset_adjoin F (s '' T) ⟨j,hj,rfl⟩⟩,rfl⟩

theorem deletion_mobile [Infinite F] [Finite V] (s : I → K)
    (hs : AlgebraicIndependent F s) (p : V → K[X]) (hp : Function.Injective p) (i : I)
    (B : I → V → V → Prop) (A : V → Prop)
    (hB : ∀ j v w, B j v w → (p v).eval (s j) = (p w).eval (s j))
    (hA : ∀ v, A v → ∃ x y, B i v x ∧ B i v y ∧ x ≠ y) :
    ∃ q : V → K[X],
      (∀ v, (q v).natDegree ≤ (p v).natDegree) ∧
      (∀ j, j ≠ i → ∀ v w, B j v w → (q v).eval (s j) = (q w).eval (s j)) ∧
      Mobile (B i) A (fun v => (q v).eval (s i)) := by
  obtain ⟨q,hq,hmatch,hinj⟩ := deletion s hs p hp i
  refine ⟨q,hq,fun j hj v w h => hmatch j hj v w (hB j v w h),?_⟩
  intro v hv
  obtain ⟨x,y,hx,hy,hne⟩ := hA v hv
  exact ⟨x,y,hx,hy,hinj.ne hne⟩

end Descent

section Specialization
variable {R J W : Type} [CommRing R] [Fintype V]

/-- A has one homogeneous row per equality. The test B j has one row for
each possible witnessing coordinate, and at least one must be nonzero. -/
def Realizes (ρ : R →+* K) (A : I → V → R) (B : J → W → V → R) : Prop :=
  ∃ x : V → K, (∀ i, ∑ v, ρ (A i v) * x v = 0) ∧
    (∀ j, ∃ w, ∑ v, ρ (B j w v) * x v ≠ 0)

/-- A failed separation forces all coordinate tests of one pair into the
row span. The same pair works on the entire solution space. -/
theorem forced_pair [Infinite K] [Finite J]
    (ρ : R →+* K) (A : I → V → R) (B : J → W → V → R)
    (h : ¬ Realizes ρ A B) :
    ∃ j, ∀ w, (fun v => ρ (B j w v)) ∈
      Submodule.span K (Set.range fun i v => ρ (A i v)) := by
  classical
  let P := Submodule.span K (Set.range fun i v => ρ (A i v))
  by_contra! hbad
  choose w hw using hbad
  let y : J → V → K := fun j v => ρ (B j (w j) v)
  have hex (j : J) : ∃ f ∈ P.dualAnnihilator, f (y j) ≠ 0 := by
    obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hw j) inferInstance
    refine ⟨f,(Submodule.mem_dualAnnihilator f).mpr ?_,hf⟩
    intro z hz'
    exact (Submodule.mem_bot K).mp (hz ▸ (show f z ∈ P.map f from
      Submodule.mem_map_of_mem hz'))
  obtain ⟨f,hf,hne⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists P.dualAnnihilator
    (fun j => Dual.eval K (V → K) (y j)) hex
  let x (v : V) := f (Pi.single v (1 : K))
  have he (z : V → K) : (∑ v, z v * x v) = f z := by
    have hh : (∑ v, z v • (Pi.single v (1 : K) : V → K)) = z := by
      funext v
      simp [Finset.sum_apply,Pi.single_apply]
    have hh' := congrArg f hh
    simpa only [map_sum,map_smul,smul_eq_mul,x] using hh'
  refine h ⟨x,?_,?_⟩
  · intro i
    exact (he (fun v => ρ (A i v))).trans ((Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨i,rfl⟩))
  · exact fun j => ⟨w j,(he (y j)).trans_ne (hne j)⟩

variable [Fintype I] [Finite W] [Finite J] [IsDomain R]

/-- Explicit common-denominator row certificate for a symbolic failure. -/
theorem cleared_pair (K : Type) [Field K] [Infinite K] [Algebra R K] [IsFractionRing R K]
    (A : I → V → R) (B : J → W → V → R)
    (h : ¬ Realizes (algebraMap R K) A B) :
    ∃ (j : J) (d : R) (c : W → I → R), d ≠ 0 ∧
      ∀ w v, d * B j w v = ∑ i, c w i * A i v := by
  obtain ⟨j,hj⟩ := forced_pair _ _ _ h
  choose a ha using fun w => (Submodule.mem_span_range_iff_exists_fun K).mp (hj w)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun p : W × I => a p.1 p.2)
  have hex (w : W) (i : I) : ∃ c : R, algebraMap R K c = (d : R) • a w i :=
    hd (w,i)
  choose c hc using hex
  refine ⟨j,d,c,nonZeroDivisors.ne_zero d.property,?_⟩
  intro w v
  have H := congrFun (ha w) v
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  apply IsFractionRing.injective R K
  simp only [map_mul,map_sum,hc,Algebra.smul_def,← H,Finset.mul_sum,mul_assoc]

/-- Transfer to arbitrary field-valued points avoiding one nonzero factor. -/
theorem specialize_one (K : Type) [Field K] [Infinite K] [Algebra R K] [IsFractionRing R K]
    (A : I → V → R) (B : J → W → V → R) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (ρ : R →+* L), ρ d ≠ 0 →
      Realizes ρ A B → Realizes (algebraMap R K) A B := by
  classical
  by_cases h : Realizes (algebraMap R K) A B
  · exact ⟨1,one_ne_zero,fun _ _ _ _ _ => h⟩
  obtain ⟨j,d,c,hd,hc⟩ := cleared_pair K _ _ h
  refine ⟨d,hd,?_⟩
  intro L _ ρ hρ hx
  obtain ⟨x,hx,hne⟩ := hx
  obtain ⟨w,hw⟩ := hne j
  exfalso
  apply mul_ne_zero hρ hw
  calc
    _ = ∑ v, ρ (d * B j w v) * x v := by simp only [map_mul,Finset.mul_sum,mul_assoc]
    _ = ∑ i, ρ (c w i) * (∑ v, ρ (A i v) * x v) := by
      simp only [hc,map_sum,map_mul,Finset.sum_mul,mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hx]

variable {P : Type} [Fintype P]

theorem specialize_family (K : Type) [Field K] [Infinite K] [Algebra R K] [IsFractionRing R K]
    (A : P → I → V → R) (B : P → J → W → V → R) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (ρ : R →+* L), ρ d ≠ 0 →
      ∀ p, Realizes ρ (A p) (B p) → Realizes (algebraMap R K) (A p) (B p) := by
  choose d hd hspec using fun p => specialize_one K (A p) (B p)
  refine ⟨∏ p, d p,Finset.prod_ne_zero_iff.mpr (fun p _ => hd p),?_⟩
  intro L _ ρ hρ p
  rw [map_prod] at hρ
  exact hspec p L ρ (Finset.prod_ne_zero_iff.mp hρ p (Finset.mem_univ _))

end Specialization

section Generic
variable {σ P J W : Type}

/-- One nonzero multivariate polynomial works for all patterns. The good set
meets every product of infinite coordinate subsets of the base field. -/
theorem generic_patterns [Fintype P] [Fintype I] [Fintype V] [Finite J] [Finite W]
    [Infinite F] (K : Type) [Field K] [Algebra (MvPolynomial σ F) K]
    [IsFractionRing (MvPolynomial σ F) K]
    (A : P → I → V → MvPolynomial σ F) (B : P → J → W → V → MvPolynomial σ F) :
    ∃ d : MvPolynomial σ F, d ≠ 0 ∧
      (∀ S : σ → Set F, (∀ i, (S i).Infinite) →
        ∃ x ∈ Set.univ.pi S, MvPolynomial.eval x d ≠ 0) ∧
      (∀ x : σ → F, MvPolynomial.eval x d ≠ 0 → ∀ p,
        Realizes (MvPolynomial.eval x) (A p) (B p) →
        Realizes (algebraMap (MvPolynomial σ F) K) (A p) (B p)) := by
  letI : Infinite (MvPolynomial σ F) :=
    Infinite.of_injective MvPolynomial.C (MvPolynomial.C_injective σ F)
  letI : Infinite K := Infinite.of_injective (algebraMap (MvPolynomial σ F) K)
    (IsFractionRing.injective _ _)
  obtain ⟨d,hd,hsp⟩ := specialize_family K A B
  refine ⟨d,hd,?_,fun x => hsp F (MvPolynomial.eval x)⟩
  intro S hS
  by_contra! h
  exact hd (MvPolynomial.funext_set S hS (fun x hx => by rw [h x hx,map_zero]))

/-- Substitute a + X (u - a). At X = 1 the independent endpoint u
recovers the original variables, proving injectivity even if a depends on u. -/
theorem homotopy_embedding {E K L : Type} [Field E] [Algebra F E] [Field K]
    [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Field L] [Algebra E[X] L] [IsFractionRing E[X] L]
    (u a : σ → E) (hu : AlgebraicIndependent F u) :
    ∃ ρ : K →+* L, ∀ j, ρ (algebraMap (MvPolynomial σ F) K (MvPolynomial.X j)) =
      algebraMap E[X] L (C (a j) + X * C (u j - a j)) := by
  let p (j : σ) := C (a j) + X * C (u j - a j)
  let g := MvPolynomial.eval₂Hom (C.comp (algebraMap F E)) p
  have e : (evalRingHom (1 : E)).comp g = (MvPolynomial.aeval (R := F) u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [g]
    · intro j
      simp [g,p,MvPolynomial.eval₂Hom_X']
  have hg : Function.Injective g := by
    intro x y h
    have he := congrArg (evalRingHom (1 : E)) h
    change ((evalRingHom (1 : E)).comp g) x = ((evalRingHom (1 : E)).comp g) y at he
    rw [e] at he
    exact (algebraicIndependent_iff_injective_aeval.mp hu) he
  let f := (algebraMap E[X] L).comp g
  have hf : Function.Injective f := (IsFractionRing.injective E[X] L).comp hg
  refine ⟨IsFractionRing.lift hf,?_⟩
  intro j
  rw [IsFractionRing.lift_algebraMap]
  simp only [f,g,RingHom.comp_apply,MvPolynomial.eval₂Hom_X',p]

end Generic

section Rows
variable {σ W R : Type} [CommRing R] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def equationRows (u : I → W → R) (p : I × V × V → Bool)
    (a : I × V × V) (z : V × W) : R :=
  if p a then
    (if z.1 = a.2.1 then u a.1 z.2 else 0) - (if z.1 = a.2.2 then u a.1 z.2 else 0)
  else 0

def testRows (R : Type) [CommRing R] (a : {a : V × V // a.1 ≠ a.2}) (j : W) (z : V × W) : R :=
  (if z = (a.val.1,j) then 1 else 0) - (if z = (a.val.2,j) then 1 else 0)

omit [DecidableEq W] in
theorem equation_eval (ρ : R →+* K) (u : I → W → R) (p : I × V × V → Bool)
    (i : I) (v w : V) (x : V × W → K) :
    (∑ z, ρ (equationRows u p (i,v,w) z) * x z) =
      if p (i,v,w) then
        (∑ j, ρ (u i j) * x (v,j)) - ∑ j, ρ (u i j) * x (w,j)
      else 0 := by
  by_cases h : p (i,v,w) = true
  · simp only [equationRows,h,if_true,map_sub,sub_mul,Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    simp [apply_ite ρ,ite_mul]
  · simp [equationRows,h]

theorem test_eval (ρ : R →+* K) (a : {a : V × V // a.1 ≠ a.2}) (j : W) (x : V × W → K) :
    (∑ z, ρ (testRows R a j z) * x z) = x (a.val.1,j) - x (a.val.2,j) := by
  simp only [testRows,map_sub,sub_mul,Finset.sum_sub_distrib]
  simp [apply_ite ρ,ite_mul]

/-- Matrix encoding of an arbitrary finite list of required equalities
between projected labels. Other coincidences are permitted. -/
theorem realizes_rows (ρ : R →+* K) (u : I → W → R) (p : I × V × V → Bool) :
    Realizes ρ (equationRows u p) (testRows R) ↔
    ∃ x : V → W → K, Function.Injective x ∧ ∀ i v w, p (i,v,w) = true →
      (∑ j, ρ (u i j) * x v j) = ∑ j, ρ (u i j) * x w j := by
  constructor
  · rintro ⟨x,hx,ht⟩
    refine ⟨fun v j => x (v,j),?_,?_⟩
    · intro v w he
      by_contra hne
      obtain ⟨j,hj⟩ := ht ⟨(v,w),hne⟩
      rw [test_eval] at hj
      exact hj (sub_eq_zero.mpr (congrFun he j))
    · intro i v w hp
      have h := hx (i,v,w)
      rw [equation_eval,if_pos hp] at h
      exact sub_eq_zero.mp h
  · rintro ⟨x,hx,ht⟩
    refine ⟨fun z => x z.1 z.2,?_,?_⟩
    · rintro ⟨i,v,w⟩
      rw [equation_eval]
      split
      · exact sub_eq_zero.mpr (ht i v w ‹_›)
      · rfl
    · intro a
      obtain ⟨j,hj⟩ := not_forall.mp (fun h => a.property (hx (funext h)))
      exact ⟨j,by rw [test_eval]; exact sub_ne_zero.mpr hj⟩

/-- Uniform real (or any infinite-field) specialization for fixed label,
row and coordinate types, over every polynomial family of directions. -/
theorem generic_projections [Fintype I] [Infinite F]
    (K : Type) [Field K] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    (V : Type) [Fintype V] [DecidableEq V] (u : I → W → MvPolynomial σ F) :
    ∃ d : MvPolynomial σ F, d ≠ 0 ∧
      (∀ S : σ → Set F, (∀ i, (S i).Infinite) →
        ∃ x ∈ Set.univ.pi S, MvPolynomial.eval x d ≠ 0) ∧
      (∀ x : σ → F, MvPolynomial.eval x d ≠ 0 →
        ∀ y : V → W → F, Function.Injective y →
        ∃ Y : V → W → K, Function.Injective Y ∧ ∀ i v w,
          (∑ j, MvPolynomial.eval x (u i j) * y v j) =
          (∑ j, MvPolynomial.eval x (u i j) * y w j) →
          (∑ j, algebraMap (MvPolynomial σ F) K (u i j) * Y v j) =
          (∑ j, algebraMap (MvPolynomial σ F) K (u i j) * Y w j)) := by
  classical
  obtain ⟨d,hd,hgrid,hsp⟩ := generic_patterns K (equationRows (V:=V) u)
    (fun _ => testRows (V:=V) (W:=W) (MvPolynomial σ F))
  refine ⟨d,hd,hgrid,?_⟩
  intro x hx y hy
  let p : I × V × V → Bool := fun a =>
    decide ((∑ j, MvPolynomial.eval x (u a.1 j) * y a.2.1 j) =
      ∑ j, MvPolynomial.eval x (u a.1 j) * y a.2.2 j)
  have h := hsp x hx p ((realizes_rows _ u p).mpr
    ⟨y,hy,fun _ _ _ e => of_decide_eq_true e⟩)
  obtain ⟨Y,hY,hmatch⟩ := (realizes_rows _ u p).mp h
  exact ⟨Y,hY,fun i v w he => hmatch i v w (decide_eq_true he)⟩

end Rows
end F6
