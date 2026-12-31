import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cokernel budget by separating the evaluation nodes

Over any field, a subspace of a finite product invariant under a diagonal
operator with distinct eigenvalues is determined by its projections.
In the spline application the factors are cokernels of the restricted
square matrices at the nodes. The standard monomials suffice if each
first excluded monomial reduces in the product of those cokernels.
-/

noncomputable section
namespace F6
open Finset Module
variable {K I V : Type} [Field K] [Fintype I]
  {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

/-- Separate the chosen node from every other node by successively applying
the diagonal operator minus an eigenvalue, renormalizing at the chosen node. -/
theorem separate_nodes (s : I → K) (hs : Function.Injective s)
    (B : Submodule K (∀ i, Y i))
    (hstable : ∀ p ∈ B, (fun i => s i • p i) ∈ B)
    (hproj : ∀ i, ∀ y : Y i, ∃ p ∈ B, p i = y) :
    B = ⊤ := by
  classical
  have isolate (i : I) (y : Y i) (S : Finset I) :
      ∃ p ∈ B, p i = y ∧ ∀ j ∈ S, j ≠ i → p j = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨p,hp,he⟩ := hproj i y
      exact ⟨p,hp,he,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨p,hp,he,hzero⟩ := ih
      by_cases hij : i = j
      · subst j
        exact ⟨p,hp,he,fun a ha hne => hzero a ((mem_insert.mp ha).resolve_left hne) hne⟩
      let q : ∀ a, Y a := fun a => (s i - s j)⁻¹ • ((s a - s j) • p a)
      have hq : q ∈ B := by
        have h := B.smul_mem (s i - s j)⁻¹
          (B.sub_mem (hstable p hp) (B.smul_mem (s j) hp))
        convert h using 1
        funext a
        simp only [q,Pi.smul_apply,Pi.sub_apply,sub_smul]
      refine ⟨q,hq,?_,?_⟩
      · have hne : s i - s j ≠ 0 := sub_ne_zero.mpr (hs.ne hij)
        simp only [q,← mul_smul,inv_mul_cancel₀ hne,one_smul,he]
      · intro a ha hne
        rcases mem_insert.mp ha with rfl | ha
        · simp [q]
        · simp [q,hzero a ha hne]
  apply top_unique
  intro x _
  choose p hp he hz using fun i => isolate i (x i) univ
  have hsum : ∑ i, p i = x := by
    funext j
    rw [sum_apply, sum_eq_single j, he]
    · exact fun i _ hij => hz i j (mem_univ _) (Ne.symm hij)
    · simp
  rw [← hsum]
  exact B.sum_mem (fun i _ => hp i)

def nodePower (s : I → K) (e : V → ∀ i, Y i) (v : V) (j : ℕ) : ∀ i, Y i :=
  fun i => s i ^ j • e v i

def standard (s : I → K) (e : V → ∀ i, Y i) (b : V → ℕ)
    (a : Σ v, Fin (b v)) : ∀ i, Y i :=
  nodePower s e a.1 a.2.val

/-- The hypothesis at degree b v includes b v = 0. It suffices to reduce
these first excluded monomials, without assuming simultaneous interpolation. -/
theorem standard_span (s : I → K) (hs : Function.Injective s) (e : V → ∀ i, Y i)
    (b : V → ℕ)
    (hgen : ∀ i, Submodule.span K (Set.range fun v => e v i) = ⊤)
    (hred : ∀ v, nodePower s e v (b v) ∈ Submodule.span K (Set.range (standard s e b))) :
    Submodule.span K (Set.range (standard s e b)) = ⊤ := by
  let B := Submodule.span K (Set.range (standard s e b))
  have hcol (v : V) (j : ℕ) (hj : j ≤ b v) : nodePower s e v j ∈ B := by
    rcases hj.eq_or_lt with rfl | hj
    · exact hred v
    · exact Submodule.subset_span ⟨⟨v,⟨j,hj⟩⟩,rfl⟩
  apply separate_nodes s hs B
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨⟨v,j⟩,rfl⟩ := hp
      convert hcol v (j.val+1) j.isLt using 1
      funext i
      simp only [standard,nodePower,pow_succ',mul_smul]
    | zero => simp only [Pi.zero_apply,smul_zero]; exact B.zero_mem
    | add x y _ _ hx hy =>
      convert B.add_mem hx hy using 1
      funext i
      simp only [Pi.add_apply,smul_add]
    | smul a x _ hx =>
      convert B.smul_mem a hx using 1
      funext i
      exact smul_comm (s i) a (x i)
  · intro i y
    have hy : y ∈ Submodule.span K (Set.range fun v => e v i) := by rw [hgen]; trivial
    induction hy using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨v,rfl⟩ := hp
      exact ⟨nodePower s e v 0,hcol v 0 (Nat.zero_le _),by simp [nodePower]⟩
    | zero => exact ⟨0,B.zero_mem,rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨q,hq,rfl⟩ := hy
      exact ⟨p+q,B.add_mem hp hq,rfl⟩
    | smul a x _ hx =>
      obtain ⟨p,hp,rfl⟩ := hx
      exact ⟨a • p,B.smul_mem a hp,rfl⟩

theorem cokernel_budget [Fintype V] [∀ i, Module.Finite K (Y i)]
    (s : I → K) (hs : Function.Injective s) (e : V → ∀ i, Y i)
    (b : V → ℕ)
    (hgen : ∀ i, Submodule.span K (Set.range fun v => e v i) = ⊤)
    (hred : ∀ v, nodePower s e v (b v) ∈ Submodule.span K (Set.range (standard s e b))) :
    (∑ i, finrank K (Y i)) ≤ ∑ v, b v := by
  have h := finrank_range_le_card (R := K) (standard s e b)
  unfold Set.finrank at h
  rw [standard_span s hs e b hgen hred,finrank_top,Module.finrank_pi_fintype] at h
  simpa [Fintype.card_sigma] using h

variable [Fintype V] [DecidableEq V]

/-- The simultaneous image of the v-th coordinate unit in the cokernels. -/
def cokerUnit (P : I → (V → K) →ₗ[K] (V → K)) (v : V) :
    ∀ i, (V → K) ⧸ (LinearMap.range (P i)) :=
  fun i => (LinearMap.range (P i)).mkQ (Pi.single v (1 : K))

theorem nullity_budget (s : I → K) (hs : Function.Injective s)
    (P : I → (V → K) →ₗ[K] (V → K)) (b : V → ℕ)
    (hred : ∀ v, nodePower s (cokerUnit P) v (b v) ∈
      Submodule.span K (Set.range (standard s (cokerUnit P) b))) :
    (∑ i, finrank K (LinearMap.ker (P i))) ≤ ∑ v, b v := by
  have hgen (i : I) : Submodule.span K (Set.range fun v => cokerUnit P v i) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := (LinearMap.range (P i)).mkQ_surjective y
    have hx : x = ∑ v, x v • (Pi.single v (1 : K) : V → K) := by
      funext j
      simp [sum_apply,Pi.single_apply]
    rw [hx,map_sum]
    apply Submodule.sum_mem
    intro v _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,rfl⟩)
  have he (i : I) : finrank K (LinearMap.ker (P i)) = finrank K ((V → K) ⧸ (LinearMap.range (P i))) := by
    have h := (LinearMap.range (P i)).finrank_quotient_add_finrank
    have hr := (P i).finrank_range_add_finrank_ker
    omega
  simp_rw [he]
  exact cokernel_budget s hs (cokerUnit P) b hgen hred

/-- Triangular presentation of the *evaluated* columns. The chosen rank is
a natural number enumeration of monomials in increasing leader order.
All terms occurring on the right precede the leader after any common shift.
Coefficients are signed so that leader minus tail is the actual column. -/
theorem triangular_budget (s : I → K) (hs : Function.Injective s)
    (P : I → (V → K) →ₗ[K] (V → K)) (b : V → ℕ)
    (r : V → ℕ → ℕ) (T : V → Finset (V × ℕ)) (c : V → V × ℕ → K)
    (hlt : ∀ v, ∀ a ∈ T v, ∀ j, r a.1 (a.2 + j) < r v (b v + j))
    (hcol : ∀ i v, s i ^ b v • (Pi.single v (1 : K) : V → K) -
      (∑ a ∈ T v, (c v a * s i ^ a.2) • (Pi.single a.1 (1 : K) : V → K)) ∈
        LinearMap.range (P i)) :
    (∑ i, finrank K (LinearMap.ker (P i))) ≤ ∑ v, b v := by
  let E := cokerUnit P
  let B := Submodule.span K (Set.range (standard s E b))
  have htail (v : V) (j : ℕ) : nodePower s E v (b v + j) =
      ∑ a ∈ T v, c v a • nodePower s E a.1 (a.2 + j) := by
    funext i
    let Q := (LinearMap.range (P i)).mkQ
    have h : Q (s i ^ b v • (Pi.single v (1 : K) : V → K)) =
        Q (∑ a ∈ T v, (c v a * s i ^ a.2) • (Pi.single a.1 (1 : K) : V → K)) :=
      (Submodule.Quotient.eq _).mpr (hcol i v)
    rw [map_smul,map_sum] at h
    simp_rw [map_smul] at h
    simp only [sum_apply,nodePower,Pi.smul_apply,pow_add,mul_smul]
    have h' := congrArg (fun x => s i ^ j • x) h
    dsimp only at h'
    rw [Finset.smul_sum] at h'
    refine Eq.trans (smul_comm _ _ _) (h'.trans ?_)
    refine sum_congr rfl ?_
    intro a _
    rw [mul_smul,smul_comm (s i ^ j) (c v a),smul_comm (s i ^ j) (s i ^ a.2)]
    rfl
  have red (n : ℕ) : ∀ v j, r v j = n → nodePower s E v j ∈ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v j hj
      rcases lt_or_ge j (b v) with hlt' | hge
      · exact Submodule.subset_span ⟨⟨v,⟨j,hlt'⟩⟩,rfl⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [htail]
      apply B.sum_mem
      intro a ha
      exact B.smul_mem _ (ih _ ((hlt v a ha d).trans_eq hj) _ _ rfl)
  exact nullity_budget s hs P b (fun v => red _ v (b v) rfl)

end F6
