import Array21Target

noncomputable section
open LinearMap Module F18 F19 F20
open scoped Finset
namespace F21

private theorem fra_complete {K : Type} [Field K] {k : ℕ} (H : Fin (2*k) → Fin k → K)
    (h : ∀ t : Finset (Fin (2*k)), #t = k → LinearIndependent K (fun i : t => H i)) :
    fullSpark21 (K := K) k H := by
  intro s hs
  obtain ⟨t,st,_,ct⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  exact (h t ct).comp (fun i : s => (⟨i.val,st i.property⟩ : t))
    (fun _ _ eq => Subtype.ext (congrArg (fun z : t => z.val) eq))

private theorem fra_minor {k : ℕ} (H : Fin (2*k) → Fin k → ℝ)
    (hi : Function.Injective (atArray H)) (f : Fin k → Fin (2*k)) (hf : Function.Injective f) :
    LinearIndependent ℝ (fun i => H (f i)) := by
  let P : Matrix (Fin k) (Fin k) (MvPolynomial (Vars k (2*k)) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (f i,j)
  let q := MvPolynomial.eval (fun z : Vars k (2*k) => if z.1 = f z.2 then (1 : ℚ) else 0)
  have one : q.mapMatrix P = 1 := by
    ext i j
    change q (MvPolynomial.X (f i,j)) = _
    simp [q,Matrix.one_apply,hf.eq_iff]
  have nd : P.det ≠ 0 := by
    intro eq
    have sp := q.map_det P
    rw [one,eq,map_zero,Matrix.det_one] at sp
    exact zero_ne_one sp
  have nz := hi.ne nd
  rw [map_zero,RingHom.map_det] at nz
  have mapP : (atArray H).mapMatrix P = Matrix.of (fun i => H (f i)) := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' (Rat.castHom ℝ) (Function.uncurry H) (f i,j)
  rw [mapP] at nz
  exact Matrix.linearIndependent_rows_of_det_ne_zero nz

theorem sparkArrayClaim : SparkArrayClaim := by
  intro k H hi
  apply fra_complete
  intro t ct
  let e : t ≃ Fin k := Finset.equivFinOfCardEq ct
  have lin := fra_minor H hi (fun j => (e.symm j).val)
    (fun _ _ h => e.symm.injective (Subtype.ext h))
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using lin.comp e e.injective

/-- A linear form on the partner gives a relation on H. If the form
vanishes on k slots, independence on the complement kills the relation. -/
theorem galeSparkClaim : GaleSparkClaim := by
  intro K _ k H J fs orth sp
  apply fra_complete
  intro t ct
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _
    (by rw [Fintype.card_coe,finrank_pi,Fintype.card_fin,ct])
  apply Eq.ge
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply bot_unique
  intro l hl
  have ht (i) (hi : i ∈ t) : l (J i) = 0 :=
    (Submodule.mem_dualAnnihilator l).mp hl _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have rel : ∑ i, l (J i) • H i = 0 := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have temp := orth ((LinearMap.proj a).smulRight l)
    simpa only [LinearMap.smulRight_apply,LinearMap.proj_apply,LinearMap.smul_apply,
      smul_eq_mul,mul_comm] using temp
  rw [← Finset.sum_add_sum_compl t,Finset.sum_eq_zero (s := t)
    (fun i hi => by rw [ht i hi,zero_smul]),zero_add,
    Finset.sum_subtype tᶜ (p := fun i => i ∈ tᶜ) (fun _ => Iff.rfl)] at rel
  have hc := fs tᶜ (by rw [Finset.card_compl,Fintype.card_fin,ct]; omega)
  have van := Fintype.linearIndependent_iff.mp hc (fun i => l (J i.val)) rel
  have le : Submodule.span K (Set.range J) ≤ ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i ∈ t
    · exact ht i h
    · exact van ⟨i,Finset.mem_compl.mpr h⟩
  rw [sp] at le
  exact (Submodule.mem_bot K).mpr (LinearMap.ker_eq_top.mp (top_unique le))

theorem galeArrayClaim : GaleArrayClaim := by
  intro k hk H hi
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have inj : Function.Injective (@arrayLeft21 k) :=
    (finCongr (two_mul k)).symm.injective.comp (Fin.castAdd_injective k k)
  have lin := fra_minor H hi arrayLeft21 inj
  have size : Fintype.card (Fin k) = finrank ℝ (Fin k → ℝ) := (finrank_pi ℝ).symm
  let e := basisOfLinearIndependentOfCardEqFinrank lin size
  have col (j) : e j = H (arrayLeft21 j) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank lin size) j
  let J := normalizedGale21 H e
  have right (a) : J (arrayRight21 a) = Pi.single a 1 := by
    simp only [J,normalizedGale21,arrayRight21,Equiv.apply_symm_apply,Fin.append_right]
  have left (i) : J (arrayLeft21 i) =
      -∑ a, e.repr (H (arrayRight21 a)) i • (Pi.single a 1 : Fin k → ℝ) := by
    simp only [J,normalizedGale21,arrayLeft21,Equiv.apply_symm_apply,Fin.append_left]
    funext a
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have sp : Submodule.span ℝ (Set.range J) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin k)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨arrayRight21 a,(right a).trans (Pi.basisFun_apply ℝ _ _).symm⟩
  have orth (d : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ) :
      ∑ i, d (H i) (J i) = 0 := by
    rw [← (finCongr (two_mul k)).symm.sum_comp (fun i => d (H i) (J i)),Fin.sum_univ_add]
    change ∑ j, d (H (arrayLeft21 j)) (J (arrayLeft21 j)) +
      ∑ a, d (H (arrayRight21 a)) (J (arrayRight21 a)) = 0
    have expn (a) : d (H (arrayRight21 a)) (J (arrayRight21 a)) =
        ∑ i, e.repr (H (arrayRight21 a)) i • d (e i) (Pi.single a 1) := by
      rw [right]
      conv_lhs => rw [← e.sum_repr (H (arrayRight21 a))]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    simp only [expn,left,← col,map_neg,map_sum,map_smul,Finset.sum_neg_distrib]
    rw [Finset.sum_comm,neg_add_cancel]
  exact ⟨e,col,right,orth,sp,galeSparkClaim H J (sparkArrayClaim H hi) orth sp⟩

set_option maxHeartbeats 300000 in
theorem arrayExclusionClaim : ArrayExclusionClaim := by
  intro H hi
  obtain ⟨e,col,gj⟩ := galeArrayClaim (k := 4) (by decide) H hi
  refine ⟨e,col,?_⟩
  generalize normalizedGale21 H e = J at gj ⊢
  have orth := gj.2.1
  have sp := gj.2.2.1
  intro E W _ _ _ _ _ _ dim C A B b mx nul ah bj ai bi
  exact frameExclusionClaim (by rw [finrank_pi,Fintype.card_fin]) dim C H
    J A B b mx (sparkArrayClaim (k := 4) H hi) orth sp nul ah bj ai bi
end F21
