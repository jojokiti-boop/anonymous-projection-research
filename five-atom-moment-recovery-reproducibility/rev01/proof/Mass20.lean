import Mass20Target

open Module F18 F19
noncomputable section
namespace F20

/-- Choose representatives only on a basis. Linear extension preserves every
rational linear relation at every step, even for unrelated report tables. -/
theorem approxClaim : ApproxClaim := by
  let b := Basis.ofVectorSpace ℚ ℝ
  have rep (x : ℝ) : ∃ f : CauSeq ℚ abs, Real.mk f = x := by
    induction x using Real.ind_mk with
    | _ f => exact ⟨f,rfl⟩
  choose c hc using rep
  let L (j : ℕ) := b.constr ℚ (fun i => c (b i) j)
  refine ⟨L, ?_⟩
  intro x
  have hx : x ∈ Submodule.span ℚ (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨c (b i),hc _,fun j => (b.constr_basis ℚ (fun i => c (b i) j) i).symm⟩
  | zero => exact ⟨0,Real.mk_zero,fun j => (map_zero (L j)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,ef⟩ := hx
    obtain ⟨g,hg,eg⟩ := hy
    exact ⟨f+g,by rw [Real.mk_add,hf,hg],fun j => by
      rw [CauSeq.add_apply,ef,eg,map_add]⟩
  | smul a x _ hx =>
    obtain ⟨f,hf,ef⟩ := hx
    refine ⟨CauSeq.const abs a * f, ?_, ?_⟩
    · rw [Real.mk_mul,Real.mk_const,hf,Rat.smul_def]
    · intro j
      rw [CauSeq.mul_apply,CauSeq.const_apply,ef,map_smul,smul_eq_mul]

private theorem eventually_eq {f g : CauSeq ℚ abs} (N : ℕ)
    (h : ∀ j ≥ N, f j = g j) : Real.mk f = Real.mk g := by
  apply Real.mk_eq.mpr
  change CauSeq.LimZero (f - g)
  intro ε he
  refine ⟨N, fun j hj => ?_⟩
  simpa [h j hj] using he

private def readAt (j : ℕ) : CauSeq ℚ abs →+ ℚ where
  toFun f := f j
  map_zero' := rfl
  map_add' _ _ := rfl

private def limit : CauSeq ℚ abs →+ ℝ where
  toFun f := Real.mk f
  map_zero' := Real.mk_zero
  map_add' _ _ := Real.mk_add

private theorem positiveEventually {L : ℕ → ℝ →ₗ[ℚ] ℚ}
    {f : ℝ → CauSeq ℚ abs} (hf : ∀ x, Real.mk (f x) = x)
    (ef : ∀ x j, f x j = L j x) {n} (w : Fin n → ℝ) :
    ∃ N, ∀ j ≥ N, ∀ i, 0 < w i → 0 < (L j (w i) : ℝ) := by
  have single (i) : ∃ N, ∀ j ≥ N, 0 < w i → 0 < (L j (w i) : ℝ) := by
    by_cases h : 0 < w i
    · obtain ⟨K,hK,N,hN⟩ := Real.mk_pos.mp ((hf _).symm ▸ h : 0 < Real.mk (f (w i)))
      refine ⟨N, fun j hj _ => Rat.cast_pos.mpr ?_⟩
      rw [← ef]
      exact hK.trans_le (hN j hj)
    · exact ⟨0,fun _ _ hi => False.elim (h hi)⟩
  choose M hM using single
  exact ⟨Finset.univ.sup M,fun j hj i => hM i j
    ((Finset.le_sup (f:=M) (Finset.mem_univ i)).trans hj)⟩

private theorem preserve {n m} {w : Masses n} {X Y : Fin m → Fin n → ℝ}
    (ha : agree w X Y) (L : ℝ →ₗ[ℚ] ℚ) :
    agree ((fun i => ↑(L (w.1 i))), fun i => ↑(L (w.2 i))) X Y := by
  intro j t
  let e := (Rat.castHom ℝ).toAddMonoidHom.comp L.toAddMonoidHom
  have y := congrArg e (ha j t)
  simp only [map_sum,apply_ite e,map_zero] at y
  exact y

private theorem read_test {L : ℕ → ℝ →ₗ[ℚ] ℚ} {f : ℝ → CauSeq ℚ abs}
    (ef : ∀ x j, f x j = L j x) {n} (w u : Fin n → ℝ) (j : ℕ) :
    (∑ i, f (w i) * f (u i)) j = L j (∑ i, (L j (w i) : ℝ) * u i) := by
  change readAt j _ = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (f (w i) * f (u i)) j = _
  rw [CauSeq.mul_apply,ef,ef,← Rat.smul_def,map_smul,smul_eq_mul]

private theorem limit_test {f : ℝ → CauSeq ℚ abs} (hf : ∀ x, Real.mk (f x) = x)
    {n} (w u : Fin n → ℝ) :
    Real.mk (∑ i, f (w i) * f (u i)) = ∑ i, w i * u i := by
  change limit _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Real.mk_mul.trans (congrArg₂ (· * ·) (hf _) (hf _)))

/-- Products need care. Applying the same rational linear functional
to the equality for the rational weights L_j(w) replaces each test
value u by L_j(u), since the multipliers are rational. We can then
take the limit of ordinary products of rational Cauchy sequences. -/
private theorem rational_tests {n m} (strict : Bool) (X Y : Fin m → Fin n → ℝ)
    (u v : Fin n → ℝ)
    (h : ∀ z ∈ admissible strict n ∩ rational n, agree z X Y → equalSum z u v)
    (w : Masses n) (hw : w ∈ admissible strict n) (ha : agree w X Y) :
    equalSum w u v := by
  obtain ⟨L,e⟩ := approxClaim
  choose f hf ef using e
  obtain ⟨M,hM⟩ := positiveEventually hf ef w.1
  obtain ⟨N,hN⟩ := positiveEventually hf ef w.2
  unfold equalSum
  rw [← limit_test hf w.1 u,← limit_test hf w.2 v]
  apply eventually_eq (max M N)
  intro j hj
  let z : Masses n := (fun i => ↑(L j (w.1 i)), fun i => ↑(L j (w.2 i)))
  have hz : z ∈ admissible strict n := by
    have left := hM j ((le_max_left M N).trans hj)
    have right := hN j ((le_max_right M N).trans hj)
    cases strict
    · change (∀ i, 0 ≤ w.1 i) ∧ (∀ i, 0 ≤ w.2 i) at hw
      constructor
      · intro i
        rcases (hw.1 i).eq_or_lt with he|hp
        · simp [z,← he]
        · exact (left i hp).le
      · intro i
        rcases (hw.2 i).eq_or_lt with he|hp
        · simp [z,← he]
        · exact (right i hp).le
    · change (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2 i) at hw
      exact ⟨fun i => left i (hw.1 i), fun i => right i (hw.2 i)⟩
  have hr : z ∈ rational n := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  rw [read_test ef,read_test ef]
  exact congrArg (L j) (h z ⟨hz,hr⟩ (preserve ha (L j)))

theorem rationalMenuClaim : RationalMenuClaim := by
  intro strict n
  obtain ⟨T,hT,e⟩ := menuClaim n (admissible strict n ∩ rational n)
  refine ⟨T,hT,?_⟩
  intro m X Y u v
  refine ⟨fun h z hz => h z (hT hz).1,?_⟩
  intro h
  exact rational_tests strict X Y u v ((e m X Y u v).mpr h)

theorem rationalFiveClaim : RationalFiveClaim := by
  intro strict
  obtain ⟨T,hT,e⟩ := reportsClaim (admissible strict 5 ∩ rational 5)
  refine ⟨T,hT,?_⟩
  intro k m H
  rw [← e k m H]
  refine ⟨fun h X Y z hz => h X Y z hz.1,?_⟩
  intro h X Y w hw ha a b
  exact rational_tests strict (reports H X) (reports H Y)
    (fun i => X i a * X i b) (fun i => Y i a * Y i b)
    (fun z hz hza => h X Y z hz hza a b) w hw ha
end F20
