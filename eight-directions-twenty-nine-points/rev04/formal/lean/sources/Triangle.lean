import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
Triangle obstruction in the graded derivative algebra.
V, W, Z stand for its degree one, two and three pieces.
The hypotheses are the two multiplication maps and their laws, the square
relations, the bounds on the three multiplication ranks, and six-wise spanning.
The passage from a collision to these hypotheses is outside this file.
-/

noncomputable section
namespace Eight24

variable {K V W Z : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Indices where a scalar coordinate is nonzero, with repetitions of vectors allowed. -/
def nzLabels (u : Fin 8 → V) (f : V →ₗ[K] K) : Finset (Fin 8) := by
  classical
  exact Finset.univ.filter (fun i => f (u i) ≠ 0)

theorem mem_nzLabels (u : Fin 8 → V) (f : V →ₗ[K] K) (i : Fin 8) :
    i ∈ nzLabels u f ↔ f (u i) ≠ 0 := by
  classical
  simp [nzLabels]

/-- A nonzero linear coordinate cannot vanish at six labels. -/
theorem six_span_support (u : Fin 8 → V)
    (sp : ∀ t : Finset (Fin 8), t.card = 6 → Submodule.span K (u '' (t : Set (Fin 8))) = ⊤)
    (f : V →ₗ[K] K) (x : V) (hx : f x ≠ 0) :
    3 ≤ (nzLabels u f).card := by
  classical
  by_contra h
  have large : 6 ≤ (nzLabels u f)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, ht, h6⟩ := Finset.exists_subset_card_eq large
  have ker : Submodule.span K (u '' (t : Set (Fin 8))) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hne
    exact (Finset.mem_compl.mp (ht hi)) ((mem_nzLabels u f i).mpr hne)
  rw [sp t h6] at ker
  exact hx (LinearMap.mem_ker.mp (ker (Submodule.mem_top : x ∈ (⊤ : Submodule K V))))
#print axioms six_span_support

theorem three_disjoint_nine {ι : Type} [Fintype ι] (a b c : Finset ι)
    (ha : 3 ≤ a.card) (hb : 3 ≤ b.card) (hc : 3 ≤ c.card)
    (ab : Disjoint a b) (bc : Disjoint b c) (ca : Disjoint c a) :
    9 ≤ Fintype.card ι := by
  classical
  have h := Finset.card_le_univ ((a ∪ b) ∪ c)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ca.symm, bc⟩),
    Finset.card_union_of_disjoint ab] at h
  omega
#print axioms three_disjoint_nine

theorem disjoint_of_zero_products (u : Fin 8 → V) (f g : V →ₗ[K] K)
    (h : ∀ i, f (u i) * g (u i) = 0) :
    Disjoint (nzLabels u f) (nzLabels u g) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact mul_ne_zero ((mem_nzLabels u f i).mp hi) ((mem_nzLabels u g i).mp hj) (h i)

/-- Two linearly independent image vectors span a map of rank at most two. -/
theorem pair_spans_image [FiniteDimensional K W] (T : V →ₗ[K] W) (y z : V)
    (rank : Module.finrank K (LinearMap.range T) ≤ 2)
    (ind : LinearIndependent K ![T y, T z]) (u : V) :
    ∃ a b : K, a • T y + b • T z = T u := by
  have dim := finrank_span_eq_card ind
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at dim
  have sub : Submodule.span K ({T y, T z} : Set W) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> exact LinearMap.mem_range_self _ _
  apply Submodule.mem_span_pair.mp
  rw [Submodule.eq_of_le_of_finrank_le sub (by rw [dim]; exact rank)]
  exact LinearMap.mem_range_self _ _
#print axioms pair_spans_image

section Product
variable (B : V →ₗ[K] V →ₗ[K] W) (C : W →ₗ[K] V →ₗ[K] Z)
  (sym : ∀ x y, B x y = B y x)
  (assoc : ∀ x y z, C (B x y) z = C (B x z) y)

include sym assoc in
theorem rotate_product (x y z : V) : C (B x y) z = C (B y z) x := by
  rw [sym x y, assoc y x z]

include sym assoc in
theorem triangle_independent (x y z : V)
    (yy : B y y = 0) (zz : B z z = 0) (tri : C (B x y) z ≠ 0) :
    LinearIndependent K ![B x y, B x z] := by
  have yz : C (B x z) y ≠ 0 := by rw [assoc x z y]; exact tri
  have d (r : V) (rr : B r r = 0) : C (B x r) r = 0 := by
    rw [rotate_product B C sym assoc x r r, rr, map_zero, LinearMap.zero_apply]
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have h₁ := congrArg (fun w => C w z) h
  have h₂ := congrArg (fun w => C w y) h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    map_zero, LinearMap.zero_apply, d z zz, d y yy, smul_zero, add_zero, zero_add] at h₁ h₂
  exact ⟨(smul_eq_zero.mp h₁).resolve_right tri, (smul_eq_zero.mp h₂).resolve_right yz⟩
#print axioms triangle_independent

include sym assoc in
/-- Normalizing a degree-three functional on xyz recovers both coordinates. -/
theorem triangle_expansion [FiniteDimensional K W] (x y z : V)
    (yy : B y y = 0) (zz : B z z = 0) (q : Z →ₗ[K] K)
    (norm : q (C (B x y) z) = 1)
    (rank : Module.finrank K (LinearMap.range (B x)) ≤ 2) (u : V) :
    B x u = q (C (B x z) u) • B x y + q (C (B x y) u) • B x z := by
  have tri : C (B x y) z ≠ 0 := by
    intro h
    rw [h, map_zero] at norm
    exact zero_ne_one norm
  obtain ⟨a,b,h⟩ := pair_spans_image (B x) y z rank
    (triangle_independent B C sym assoc x y z yy zz tri) u
  have d (r : V) (rr : B r r = 0) : C (B x r) r = 0 := by
    rw [rotate_product B C sym assoc x r r, rr, map_zero, LinearMap.zero_apply]
  have n' : q (C (B x z) y) = 1 := by rw [assoc x z y]; exact norm
  rw [assoc x z u, assoc x y u, ← h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    d z zz, d y yy, map_zero, smul_eq_mul, norm, n', mul_one, mul_zero, add_zero, zero_add]
#print axioms triangle_expansion

include sym assoc in
theorem triangle_square [FiniteDimensional K W] (x y z : V)
    (yy : B y y = 0) (zz : B z z = 0) (q : Z →ₗ[K] K)
    (norm : q (C (B x y) z) = 1)
    (rank : Module.finrank K (LinearMap.range (B x)) ≤ 2) (u : V) :
    q (C (B u u) x) = 2 * (q (C (B x z) u) * q (C (B x y) u)) := by
  rw [assoc u u x, sym u x, triangle_expansion B C sym assoc x y z yy zz q norm rank u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring
#print axioms triangle_square


include sym assoc in
/-- The identity in degree three before applying the functional. -/
theorem triangle_vector_square [FiniteDimensional K W] (x y z : V)
    (yy : B y y = 0) (zz : B z z = 0) (q : Z →ₗ[K] K)
    (norm : q (C (B x y) z) = 1)
    (rank : Module.finrank K (LinearMap.range (B x)) ≤ 2) (u : V) :
    C (B u u) x = (2 * (q (C (B x z) u) * q (C (B x y) u))) • C (B x y) z := by
  have h := triangle_expansion B C sym assoc x y z yy zz q norm rank u
  have d (r : V) (rr : B r r = 0) : C (B x r) r = 0 := by
    rw [rotate_product B C sym assoc x r r, rr, map_zero, LinearMap.zero_apply]
  have yz : C (B x y) u = q (C (B x y) u) • C (B x y) z := by
    calc
      _ = C (B x u) y := assoc x y u
      _ = _ := by
        rw [h]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          d y yy, smul_zero, zero_add, assoc x z y]
  have zy : C (B x z) u = q (C (B x z) u) • C (B x y) z := by
    calc
      _ = C (B x u) z := assoc x z u
      _ = _ := by
        rw [h]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          d z zz, smul_zero, add_zero]
  rw [assoc u u x, sym u x, h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  conv_lhs =>
    arg 1
    arg 2
    rw [yz]
  conv_lhs =>
    arg 2
    arg 2
    rw [zy]
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring
#print axioms triangle_vector_square

include sym assoc in
theorem triangle_disjoint [NeZero (2 : K)] [FiniteDimensional K W] (u : Fin 8 → V)
    (sq : ∀ i, B (u i) (u i) = 0) (x y z : V)
    (yy : B y y = 0) (zz : B z z = 0) (q : Z →ₗ[K] K)
    (norm : q (C (B x y) z) = 1)
    (rank : Module.finrank K (LinearMap.range (B x)) ≤ 2) :
    Disjoint (nzLabels u (q.comp (C (B z x)))) (nzLabels u (q.comp (C (B x y)))) := by
  apply disjoint_of_zero_products
  intro i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sym z x]
  have h := triangle_square B C sym assoc x y z yy zz q norm rank (u i)
  rw [sq i, map_zero, LinearMap.zero_apply, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
#print axioms triangle_disjoint

/-- Extraction of an ordinary scalar coordinate from a nonzero product. -/
theorem triangle_dual {w : Z} (hw : w ≠ 0) : ∃ q : Z →ₗ[K] K, q w = 1 := by
  classical
  have h : w ∉ (⊥ : Submodule K Z) := by simpa using hw
  have sep := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    (⊥ : Submodule K Z) w).mp h
  obtain ⟨g, hg⟩ := not_forall.mp sep
  have gn : g w ≠ 0 := fun h0 => hg fun _ => h0
  exact ⟨(g w)⁻¹ • g, inv_mul_cancel₀ gn⟩
#print axioms triangle_dual

include sym assoc in
/-- A retained nonzero triple is impossible under the rank and spanning hypotheses. -/
theorem triangle_obstruction [NeZero (2 : K)] [FiniteDimensional K W]
    (u : Fin 8 → V)
    (sp : ∀ t : Finset (Fin 8), t.card = 6 → Submodule.span K (u '' (t : Set (Fin 8))) = ⊤)
    (sq : ∀ i, B (u i) (u i) = 0) (i j k : Fin 8)
    (ri : Module.finrank K (LinearMap.range (B (u i))) ≤ 2)
    (rj : Module.finrank K (LinearMap.range (B (u j))) ≤ 2)
    (rk : Module.finrank K (LinearMap.range (B (u k))) ≤ 2) :
    C (B (u i) (u j)) (u k) = 0 := by
  by_contra tri
  obtain ⟨q, norm⟩ := triangle_dual (K := K) tri
  have nj : q (C (B (u j) (u k)) (u i)) = 1 := by
    rw [← rotate_product B C sym assoc (u i) (u j) (u k)]
    exact norm
  have nk : q (C (B (u k) (u i)) (u j)) = 1 := by
    rw [← rotate_product B C sym assoc (u j) (u k) (u i)]
    exact nj
  have hi := six_span_support u sp (q.comp (C (B (u i) (u j)))) (u k)
    (ne_of_eq_of_ne norm one_ne_zero)
  have hj := six_span_support u sp (q.comp (C (B (u j) (u k)))) (u i)
    (ne_of_eq_of_ne nj one_ne_zero)
  have hk := six_span_support u sp (q.comp (C (B (u k) (u i)))) (u j)
    (ne_of_eq_of_ne nk one_ne_zero)
  have dis := triangle_disjoint B C sym assoc u sq
  have bound := three_disjoint_nine _ _ _ hi hj hk
    (dis (u j) (u k) (u i) (sq k) (sq i) q nj rj)
    (dis (u k) (u i) (u j) (sq i) (sq j) q nk rk)
    (dis (u i) (u j) (u k) (sq j) (sq k) q norm ri)
  rw [Fintype.card_fin] at bound
  omega
#print axioms triangle_obstruction

end Product
end Eight24

