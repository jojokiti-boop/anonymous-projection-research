import Triangle

/-!
From graded tables to the triangle obstruction. The hypotheses are literally
linear relations on column tables, a support budget for basis exchanges, and
information on the greedy prefixes. No graded product or rank bound is input.
-/
noncomputable section
namespace Eight25
variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem six_all (u : Fin 8 → V)
    (sp : ∀ t : Finset (Fin 8), t.card = 6 → Submodule.span K (u '' (t : Set (Fin 8))) = ⊤) :
    Submodule.span K (Set.range u) = ⊤ := by
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (show 6 ≤ (Finset.univ : Finset (Fin 8)).card by simp)
  apply top_unique
  exact (sp t ht).symm.le.trans (Submodule.span_mono (Set.image_subset_range u t))

theorem coords {I : Type} [Fintype I] (u : I → V) (sp : Submodule.span K (Set.range u) = ⊤) :
    ∃ a : V →ₗ[K] (I → K), ∀ x, ∑ i, a x i • u i = x := by
  obtain ⟨a,h⟩ := (Fintype.linearCombination K u).exists_rightInverse_of_surjective
    ((Fintype.range_linearCombination K u).trans sp)
  refine ⟨a, fun x => ?_⟩
  rw [← Fintype.linearCombination_apply]
  exact DFunLike.congr_fun h x

/-- Relations among order d columns must survive appending a derivative. -/
def Descends (K : Type) [Field K] [Module K V] [Module K W]
    {I : Type} [Fintype I] (u : I → V) (v : I → W) : Prop :=
  ∀ a : I → K, ∑ i, a i • u i = 0 → ∑ i, a i • v i = 0

theorem descend {I : Type} [Fintype I] (u : I → V) (v : I → W)
    (sp : Submodule.span K (Set.range u) = ⊤) (rel : Descends K u v) :
    ∃ D : V →ₗ[K] W, ∀ i, D (u i) = v i := by
  classical
  obtain ⟨a,h⟩ := coords u sp
  refine ⟨(Fintype.linearCombination K v).comp a, fun j => ?_⟩
  have e (X : Type) [AddCommGroup X] [Module K X] (r : I → X) :
      ∑ i, (if i = j then (1 : K) else 0) • r i = r j := by
    simp [ite_smul]
  have b := rel (fun i => a (u j) i - (if i = j then (1 : K) else 0))
  simp only [sub_smul, Finset.sum_sub_distrib, e V u, e W v, h, sub_self, true_implies,
    sub_eq_zero] at b
  simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply] using b

theorem exchange {I : Type} [Fintype I] (b : Module.Basis I K W) (w : W) (hn : w ≠ 0) :
    ∃ j, Submodule.span K (insert w (b '' {i | i ≠ j})) = ⊤ := by
  classical
  have ex : ∃ j, b.repr w j ≠ 0 := by
    by_contra! e
    apply hn
    rw [← b.sum_repr w]
    simp [e]
  obtain ⟨j,hj⟩ := ex
  let U := Submodule.span K (insert w (b '' {i | i ≠ j}))
  have rest (i : I) (hi : i ≠ j) : b i ∈ U :=
    Submodule.subset_span (Set.mem_insert_of_mem w ⟨i,hi,rfl⟩)
  have other : ∑ i ∈ Finset.univ.erase j, b.repr w i • b i ∈ U := by
    apply U.sum_mem
    intro i hi
    exact U.smul_mem _ (rest i (Finset.mem_erase.mp hi).1)
  have eq := Finset.sum_erase_add Finset.univ (fun i => b.repr w i • b i)
    (Finset.mem_univ j)
  rw [b.sum_repr w] at eq
  dsimp only at eq
  have bx : b j ∈ U := by
    apply (U.smul_mem_iff hj).mp
    rw [eq_sub_of_add_eq' eq]
    exact U.sub_mem (Submodule.subset_span (Set.mem_insert _ _)) other
  refine ⟨j, top_unique (b.span_eq.symm.le.trans ?_)⟩
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  by_cases e : i = j
  · exact e.symm ▸ bx
  · exact rest i e

/-- A retained first block of at most two columns. -/
def Prefix (K : Type) [Field K] [Module K W] (v : Fin 8 → W) : Prop :=
  ∃ s : Finset (Fin 8), s.card ≤ 2 ∧ ∀ j, v j ∈ Submodule.span K (v '' (s : Set (Fin 8)))

theorem prefix_bound [FiniteDimensional K W]
    (u : Fin 8 → V) (sp : Submodule.span K (Set.range u) = ⊤)
    (D : V →ₗ[K] W) (pr : Prefix K (fun j => D (u j))) :
    Module.finrank K (LinearMap.range D) ≤ 2 := by
  obtain ⟨s,hs,h⟩ := pr
  let v := fun j : s => D (u j.val)
  let U := Submodule.span K (Set.range v)
  have a : Submodule.span K (Set.range u) ≤ U.comap D := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_comap.mpr
    refine Submodule.span_mono ?_ (h j)
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨⟨k,hk⟩,rfl⟩
  have b : LinearMap.range D ≤ U := by
    rw [sp] at a
    rintro _ ⟨x,rfl⟩
    exact a (Submodule.mem_top (x := x))
  refine (Submodule.finrank_mono b).trans ((finrank_range_le_card (R := K) v).trans ?_)
  simpa using hs

/-- Reconstruct the two pieces of multiplication. No choice of the coordinate
    right inverse is required as an extra hypothesis. -/
theorem build_products (u : Fin 8 → V) (sp : Submodule.span K (Set.range u) = ⊤)
    (D : Fin 8 → V →ₗ[K] W) (E : Fin 8 → W →ₗ[K] Z)
    (d : ∀ i j, D i (u j) = D j (u i)) (e : ∀ i j x, E i (D j x) = E j (D i x)) :
    ∃ (B : V →ₗ[K] V →ₗ[K] W) (C : W →ₗ[K] V →ₗ[K] Z),
      (∀ x y, B x y = B y x) ∧ (∀ x y z, C (B x y) z = C (B x z) y) ∧
      (∀ i, B (u i) = D i) ∧ (∀ i x y, C (B x y) (u i) = E i (B x y)) := by
  obtain ⟨a,h⟩ := coords u sp
  let B := (Fintype.linearCombination K D).comp a
  let C := ((Fintype.linearCombination K E).comp a).flip
  have b (x y : V) : B x y = ∑ i, a x i • D i y := by
    simp only [B, LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
  have c (w : W) (x : V) : C w x = ∑ i, a x i • E i w := by
    simp only [C, LinearMap.flip_apply, LinearMap.comp_apply, Fintype.linearCombination_apply,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have right (x : V) (j : Fin 8) : B x (u j) = D j x := by
    calc
      _ = ∑ i, a x i • D j (u i) := by rw [b]; exact Finset.sum_congr rfl fun i _ => by rw [d i j]
      _ = D j (∑ i, a x i • u i) := by simp only [map_sum, map_smul]
      _ = _ := by rw [h]
  have sym (x y : V) : B x y = B y x := by
    calc
      _ = ∑ i, a x i • B y (u i) := by simp only [b x y, right]
      _ = B y (∑ i, a x i • u i) := by simp only [map_sum, map_smul]
      _ = _ := by rw [h]
  have swap (x y : V) (i : Fin 8) : E i (B x y) = C (D i x) y := by
    rw [sym x y, b, c, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, e i j]
  have assoc (x y z : V) : C (B x y) z = C (B x z) y := by
    calc
      _ = ∑ i, a z i • C (B x (u i)) y := by simp only [c (B x y) z, right, swap]
      _ = C (B x (∑ i, a z i • u i)) y := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = _ := by rw [h]
  refine ⟨B,C,sym,assoc,fun i => ?_,fun i x y => ?_⟩
  · exact LinearMap.ext fun x => (sym (u i) x).trans (right x i)
  · rw [assoc, right, swap]

abbrev Pair := Fin 8 × Fin 8

/-- A common mixed basis. The support budget counts slope labels across
    the retained columns in all degrees. Each exchanged square saves one. -/
def Budget {I : Type} [Fintype I] (b : Module.Basis I K W)
    (v : Fin 8 → Fin 8 → W) (rest need : ℕ) : Prop :=
  need = rest + 2 * Fintype.card I ∧
    ∀ j a, Submodule.span K (insert (v j j) (b '' {i | i ≠ a})) = ⊤ →
      need ≤ rest + 2 * (Fintype.card I - 1) + 1

theorem square_zero {I : Type} [Fintype I] (b : Module.Basis I K W)
    (v : Fin 8 → Fin 8 → W) {rest need : ℕ} (bud : Budget b v rest need) :
    ∀ j, v j j = 0 := by
  intro j
  by_contra hn
  obtain ⟨a,ha⟩ := exchange b (v j j) hn
  have good := bud.2 j a ha
  have full := bud.1
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  omega

theorem table_obstruction [NeZero (2 : K)] [FiniteDimensional K W]
    (u : Fin 8 → V) (v : Fin 8 → Fin 8 → W) (w : Fin 8 → Fin 8 → Fin 8 → Z)
    (sp : ∀ t : Finset (Fin 8), t.card = 6 → Submodule.span K (u '' (t : Set (Fin 8))) = ⊤)
    (sym : ∀ i j, v i j = v j i) (rot : ∀ i j k, w i j k = w j i k)
    (rel₁ : ∀ i, Descends K u (v i))
    (rel₂ : ∀ i, Descends K (fun p : Pair => v p.1 p.2) (fun p => w i p.1 p.2))
    {I : Type} [Fintype I] (b : Module.Basis I K W)
    (edges : ∀ a, ∃ p q, p ≠ q ∧ b a = v p q)
    {rest need : ℕ} (bud : Budget b v rest need)
    (i j k : Fin 8) (pi : Prefix K (v i)) (pj : Prefix K (v j)) (pk : Prefix K (v k)) :
    w k i j = 0 := by
  have su := six_all u sp
  have sv : Submodule.span K (Set.range (fun p : Pair => v p.1 p.2)) = ⊤ := by
    refine top_unique (b.span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨a,rfl⟩
    obtain ⟨p,q,_,e⟩ := edges a
    exact ⟨(p,q),e.symm⟩
  choose D hd using fun t => descend u (v t) su (rel₁ t)
  choose E he using fun t => descend _ _ sv (rel₂ t)
  have hh (i j k : Fin 8) : E i (v j k) = w i j k := he i (j,k)
  have d (a c : Fin 8) : D a (u c) = D c (u a) := by rw [hd,hd,sym]
  have e (a c : Fin 8) (x : V) : E a (D c x) = E c (D a x) := by
    have e' : (E a).comp (D c) = (E c).comp (D a) := by
      apply LinearMap.ext_on su
      rintro _ ⟨l,rfl⟩
      simp only [LinearMap.comp_apply,hd,hh,rot a c l]
    exact DFunLike.congr_fun e' x
  obtain ⟨B,C,s,a,bb,cc⟩ := build_products u su D E d e
  have sq (x : Fin 8) : B (u x) (u x) = 0 := by
    rw [bb,hd,square_zero b v bud]
  have bd (x : Fin 8) (pr : Prefix K (v x)) :
      Module.finrank K (LinearMap.range (B (u x))) ≤ 2 := by
    rw [bb]
    apply prefix_bound u su
    simpa only [hd] using pr
  have h := Eight24.triangle_obstruction B C s a u sp sq i j k (bd i pi) (bd j pj) (bd k pk)
  rw [cc, bb,hd,hh] at h
  exact h
#print axioms exchange
#print axioms prefix_bound
#print axioms build_products
#print axioms square_zero
#print axioms table_obstruction
end Eight25
