import Graded

/-!
An actual filtered module. The operators are additive and obey Leibniz with
the indicated scalar derivatives. Linear independence of the chosen columns
and the combinatorial/capacity estimates remain separate hypotheses.
-/
noncomputable section
namespace Eight25
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {I J : Type}

/-- Degree piece as a submodule of the ambient quotient. -/
def Piece (U : Submodule K M) (X : I → M) : Submodule K (M ⧸ U) :=
  Submodule.span K (Set.range fun i => U.mkQ (X i))

def entry (U : Submodule K M) (X : I → M) (i : I) : Piece U X :=
  ⟨U.mkQ (X i), Submodule.subset_span ⟨i,rfl⟩⟩

theorem entry_zero (U : Submodule K M) (X : I → M) (g : J → I)
    [Fintype J] (a : J → K) :
    ∑ i, a i • entry U X (g i) = 0 ↔ ∑ i, a i • X (g i) ∈ U := by
  rw [← (Piece U X).subtype_injective.eq_iff]
  conv_rhs => rw [← U.ker_mkQ, LinearMap.mem_ker]
  simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply, entry]

theorem entry_full (U : Submodule K M) (X : I → M) :
    Submodule.span K (Set.range (entry U X)) = ⊤ := by
  let P := Submodule.span K (Set.range (entry U X))
  let f := (Piece U X).subtype
  have h : Piece U X ≤ Submodule.map f P := by
    unfold Piece
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨entry U X i, Submodule.subset_span ⟨i,rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,eq⟩ := h x.property
  have e : y = x := (Piece U X).subtype_injective eq
  exact e ▸ hy

theorem entry_combo (U : Submodule K M) (X : I → M) (g : J → I)
    [Fintype J] (j : I) (a : J → K)
    (hs : X j - ∑ i, a i • X (g i) ∈ U) :
    entry U X j = ∑ i, a i • entry U X (g i) := by
  apply (Piece U X).subtype_injective
  rw [← U.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hs
  simpa only [map_sum, map_smul, Submodule.subtype_apply, entry] using hs

/-- If all raw columns are generated modulo U by each six, the
corresponding quotient labels span the actual degree piece. -/
theorem six_raw (U : Submodule K M) (X : Fin 8 → M)
    (raw : ∀ s : Finset (Fin 8), s.card = 6 → ∀ j, ∃ a : s → K,
      X j - ∑ i, a i • X i.val ∈ U) :
    ∀ s : Finset (Fin 8), s.card = 6 →
      Submodule.span K (entry U X '' (s : Set (Fin 8))) = ⊤ := by
  intro s hs
  refine top_unique ((entry_full U X).symm.le.trans ?_)
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  obtain ⟨a,h⟩ := raw s hs j
  rw [entry_combo U X (fun i : s => i.val) j a h]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,i.property,rfl⟩)

/-- Greedy prefixes can also be given as raw reductions. -/
theorem prefix_raw (U : Submodule K M) (X : Pair → M) (i : Fin 8)
    (raw : ∃ s : Finset (Fin 8), s.card ≤ 2 ∧ ∀ j, ∃ a : s → K,
      X (i,j) - ∑ k, a k • X (i,k.val) ∈ U) :
    Prefix K (fun j => entry U X (i,j)) := by
  obtain ⟨s,hs,h⟩ := raw
  refine ⟨s,hs,fun j => ?_⟩
  obtain ⟨a,r⟩ := h j
  dsimp only
  rw [entry_combo U X (fun k : s => (i,k.val)) (i,j) a r]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.val,k.property,rfl⟩)

structure System (K M : Type) [Field K] [AddCommGroup M] [Module K M] where
  P : M
  δ : Fin 8 → M →+ M
  d : Fin 8 → K → K
  leib : ∀ i (a : K) x, δ i (a • x) = d i a • x + a • δ i x
  commute : ∀ i j x, δ i (δ j x) = δ j (δ i x)

namespace System
variable (T : System K M)

theorem raise_span {S : Set M} {U : Submodule K M} (i : Fin 8)
    (s : S ⊆ U) (step : ∀ x ∈ S, T.δ i x ∈ U) (y : M)
    (hy : y ∈ Submodule.span K S) : T.δ i y ∈ U := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact step x hx
  | zero => rw [map_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul a x hx ih =>
    rw [T.leib]
    exact U.add_mem (U.smul_mem _ (Submodule.span_le.mpr s hx)) (U.smul_mem _ ih)

theorem push (U L : Submodule K M) (X : I → M) (Y : J → M) [Fintype I]
    (i : Fin 8) (g : I → J) (step : ∀ x ∈ U, T.δ i x ∈ L)
    (incl : ∀ j, X j ∈ L) (next : ∀ j, T.δ i (X j) = Y (g j)) :
    Descends K (entry U X) (fun j => entry L Y (g j)) := by
  intro a h
  have e := step _ ((entry_zero U X id a).mp h)
  rw [map_sum] at e
  simp only [T.leib, next, Finset.sum_add_distrib] at e
  apply (entry_zero L Y g a).mpr
  exact (L.add_mem_iff_right (L.sum_mem fun j _ => L.smul_mem (T.d i (a j)) (incl j))).mp e

def X (i : Fin 8) := T.δ i T.P
def Y (p : Pair) := T.δ p.1 (T.X p.2)
def H (p : Fin 8 × Pair) := T.δ p.1 (T.Y p.2)
def J₀ := Submodule.span K ({T.P} : Set M)
def J₁ := Submodule.span K (insert T.P (Set.range T.X))
def J₂ := Submodule.span K (insert T.P (Set.range T.X) ∪ Set.range T.Y)

def u := entry T.J₀ T.X
def v (i j : Fin 8) := entry T.J₁ T.Y (i,j)
def w (i j k : Fin 8) := entry T.J₂ T.H (i,j,k)

theorem rel₁ (i : Fin 8) : Descends K T.u (T.v i) := by
  apply T.push T.J₀ T.J₁ T.X T.Y i (fun j => (i,j))
  · apply T.raise_span
    · exact Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_insert _ _))
    · rintro _ (e : _ = T.P)
      rw [e]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  · exact fun j => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
  · exact fun _ => rfl

theorem rel₂ (i : Fin 8) :
    Descends K (fun p : Pair => T.v p.1 p.2) (fun p => T.w i p.1 p.2) := by
  apply T.push T.J₁ T.J₂ T.Y T.H i (fun j => (i,j))
  · apply T.raise_span
    · exact fun _ h => Submodule.subset_span (Or.inl h)
    · rintro _ (rfl | ⟨j,rfl⟩)
      · exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
      · exact Submodule.subset_span (Or.inr ⟨(i,j),rfl⟩)
  · exact fun j => Submodule.subset_span (Or.inr ⟨j,rfl⟩)
  · exact fun _ => rfl

theorem vsym (i j : Fin 8) : T.v i j = T.v j i := by
  apply Subtype.ext
  change T.J₁.mkQ (T.δ i (T.δ j T.P)) = T.J₁.mkQ (T.δ j (T.δ i T.P))
  rw [T.commute]

theorem wsym (i j k : Fin 8) : T.w i j k = T.w j i k := by
  apply Subtype.ext
  change T.J₂.mkQ (T.δ i (T.δ j (T.X k))) = T.J₂.mkQ (T.δ j (T.δ i (T.X k)))
  rw [T.commute]

def First : Prop := ∀ s : Finset (Fin 8), s.card = 6 → ∀ j, ∃ a : s → K,
      T.X j - ∑ i, a i • T.X i.val ∈ T.J₀

def Selected (i : Fin 8) : Prop := ∃ s : Finset (Fin 8), s.card ≤ 2 ∧ ∀ j, ∃ a : s → K,
      T.Y (i,j) - ∑ k, a k • T.Y (i,k.val) ∈ T.J₁

/-- The triple belongs to the *actual* span through order two. -/
theorem derivative_obstruction [NeZero (2 : K)] [FiniteDimensional K M]
    (sp : T.First)
    {I : Type} [Fintype I] (b : Module.Basis I K (Piece T.J₁ T.Y))
    (edges : ∀ a, ∃ p q, p ≠ q ∧ b a = T.v p q)
    {rest need : ℕ} (bud : Budget b T.v rest need)
    (i j k : Fin 8) (pi : T.Selected i) (pj : T.Selected j) (pk : T.Selected k) :
    T.δ k (T.δ i (T.δ j T.P)) ∈ T.J₂ := by
  have r := table_obstruction T.u T.v T.w (six_raw _ _ sp) T.vsym T.wsym
    T.rel₁ T.rel₂ b edges bud i j k
    (prefix_raw _ _ i pi) (prefix_raw _ _ j pj) (prefix_raw _ _ k pk)
  exact (Submodule.Quotient.mk_eq_zero T.J₂).mp (congrArg Subtype.val r)

#print axioms push
#print axioms rel₁
#print axioms rel₂
#print axioms derivative_obstruction
end System
end Eight25
