import Binomial

/-!
A single row minor monitors the rank loss from restricting to a different
vertex set at each colour. Its column degrees pay exactly the cumulative
cost used in the binomial comparison.
-/
namespace Erasure
noncomputable section
open Matrix Polynomial Module Finset

variable {m d : ℕ} {ι J K : Type*} [Field K] [Fintype ι]

def columnCost (p : ι → K[X]) := univ.sup (fun i => (p i).natDegree)

theorem expand_columns (R : Pattern m ι) (s : Fin m → K) (z : K) (q : ℕ)
    (A : Finset (ι → K[X])) (li : LinearIndepOn K (values z) (A : Set (ι → K[X])))
    (sub : (A : Set (ι → K[X])) ⊆ tuples R s ∅ q) :
    ∃ B : Finset (ι → K[X]), A ⊆ B ∧ LinearIndepOn K (values z) (B : Set (ι → K[X])) ∧
      (B : Set (ι → K[X])) ⊆ tuples R s ∅ q ∧ B.card = heightAt R s z q ∧
      ∑ p ∈ B, columnCost p ≤ q * (B.card - A.card) + ∑ p ∈ A, columnCost p := by
  classical
  let U := li.extend sub
  have u : LinearIndepOn K (values z) U := li.linearIndepOn_extend sub
  haveI : Finite U := u.linearIndependent.finite
  letI : Fintype U := Fintype.ofFinite U
  let B := U.toFinset
  have e : (B : Set (ι → K[X])) = U := Set.coe_toFinset U
  have l : A ⊆ B := fun x hx => Set.mem_toFinset.mpr (li.subset_extend sub hx)
  have r : (B : Set (ι → K[X])) ⊆ tuples R s ∅ q := e.symm ▸ li.extend_subset sub
  refine ⟨B,l,by rw [e]; exact u,r,?_,?_⟩
  · have t := finrank_span_eq_card u.linearIndependent
    change finrank K (Submodule.span K (Set.range (U.restrict (values z)))) = _ at t
    rw [Set.range_restrict,show Submodule.span K ((values z) '' U) =
      _ from li.span_image_extend_eq_span_image sub] at t
    have h : (values z) '' (tuples R s ∅ q : Set _) = (space R s ∅ q z : Set (ι → K)) := by
      ext f
      exact Iff.rfl
    rw [h,Submodule.span_eq] at t
    exact (Set.toFinset_card U).trans t.symm
  rw [←sum_sdiff l,←card_sdiff_of_subset l]
  refine Nat.add_le_add_right ?_ _
  have k (x) (hx : x ∈ B \ A) : columnCost x ≤ q := by
    have p : x ∈ tuples R s ∅ q := r (mem_sdiff.mp hx).1
    exact Finset.sup_le (fun i _ => p.1 i)
  simpa only [smul_eq_mul,mul_comm] using sum_le_card_nsmul _ _ q k

theorem graded_columns (R : Pattern m ι) (s : Fin m → K) (z : K) (q : ℕ) :
    ∃ B : Finset (ι → K[X]), LinearIndepOn K (values z) (B : Set (ι → K[X])) ∧
      (B : Set (ι → K[X])) ⊆ tuples R s ∅ q ∧ B.card = heightAt R s z q ∧
      ∑ p ∈ B, columnCost p ≤ budget (heightAt R s z) q := by
  classical
  induction q with
  | zero =>
    obtain ⟨B,_,a,b,c,e⟩ := expand_columns R s z 0 ∅
      (by simp [linearIndepOn_empty]) (by simp)
    exact ⟨B,a,b,c,by simpa [budget] using e⟩
  | succ q ih =>
    obtain ⟨A,a,b,c,e⟩ := ih
    obtain ⟨B,l,u,w,t,g⟩ := expand_columns R s z (q+1) A a
      (fun p hp => ⟨fun i => Nat.le_succ_of_le ((b hp).1 i),(b hp).2⟩)
    refine ⟨B,u,w,t,?_⟩
    have mono : Monotone (heightAt R s z) := fun _ _ h =>
      Submodule.finrank_mono (larger (Finset.Subset.refl _) h _)
    have i := old_cost _ mono q
    have j := old_cost _ mono (q+1)
    rw [sum_range_succ] at j
    have m := Nat.mul_le_mul_left (q+1) (card_le_card l)
    rw [c,t,Nat.succ_mul _ (heightAt R s z q)] at m
    rw [t,c,Nat.mul_sub_left_distrib,Nat.succ_mul _ (heightAt R s z q)] at g
    omega

variable [Fintype J]

theorem pivot (A : Matrix ι J K) (li : LinearIndependent K A.col) :
    ∃ v : J → ι, LinearIndependent K (fun j => A.row (v j)) := by
  classical
  have h := linearIndepOn_empty K A.row
  let sub := Set.empty_subset (Set.univ : Set ι)
  let U := h.extend sub
  have i : LinearIndepOn K A.row U := h.linearIndepOn_extend sub
  have y := finrank_span_eq_card i.linearIndependent
  change finrank K (Submodule.span K (Set.range (U.restrict A.row))) = _ at y
  rw [Set.range_restrict,show Submodule.span K (A.row '' U) =
    _ from h.span_image_extend_eq_span_image sub,Set.image_univ,
    ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card li] at y
  let e := Fintype.equivOfCardEq y
  exact ⟨fun j => (e j).val,i.linearIndependent.comp e e.injective⟩

theorem det_witness [DecidableEq J] (A : Matrix J J K)
    (li : LinearIndependent K A.row) : A.det ≠ 0 := by
  have t : ⊤ ≤ Submodule.span K (Set.range A.row) := by
    apply le_of_eq
    symm
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card li]; simp)
  let b := Basis.mk li t
  have h := (Pi.basisFun K J).isUnit_det b
  rw [Basis.det_apply] at h
  have eq : (Pi.basisFun K J).toMatrix b = A.transpose := by
    ext i j; simp [b,Basis.toMatrix_apply]
  rw [eq,det_transpose] at h
  exact h.ne_zero


theorem cost_det [DecidableEq J] (p : J → ι → K[X]) (v : J → ι) :
    (Matrix.of (fun i j => p j (v i))).det.natDegree ≤ ∑ j, columnCost (p j) := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  exact sum_le_sum (fun j _ => le_sup (f := fun i => (p j i).natDegree) (mem_univ (v (σ j))))

def visible (V : Submodule K (ι → K)) (A : Finset ι) :=
  finrank K (LinearMap.range (observe V (A : Set ι)))

theorem partly [DecidableEq ι] (V : Submodule K (ι → K)) (A : Finset ι)
    (M : Matrix J J K) (v : J → ι) (cols : ∀ j, ∃ w ∈ V, M.col j = fun i => w (v i)) :
    (∑ j, if v j ∈ A then 1 else 0) ≤ (Fintype.card J - M.rank) + visible V A := by
  classical
  let F : V →ₗ[K] (J → K) := {
    toFun p j := p.val (v j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have rg : M.rank ≤ finrank K (LinearMap.range F) := by
    rw [rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨w,hw,h⟩ := cols j
    exact ⟨⟨w,hw⟩,h.symm⟩
  let U := observe V (A : Set ι)
  let B := univ.filter (fun j => v j ∉ A)
  let G : V →ₗ[K] (LinearMap.range U × (B → K)) := {
    toFun p := (⟨U p,⟨p,rfl⟩⟩,fun j => p.val (v j))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have ker : LinearMap.ker G ≤ LinearMap.ker F := by
    intro p hp
    have t : G p = 0 := hp
    change F p = 0
    funext j
    by_cases h : v j ∈ A
    · exact congrFun (congrArg (fun w => w.1.val) t) ⟨v j,h⟩
    exact congrFun (congrArg Prod.snd t) ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have e := Submodule.finrank_mono ker
  have f := F.finrank_range_add_finrank_ker
  have g := G.finrank_range_add_finrank_ker
  have l := (LinearMap.range G).finrank_le
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at l
  have eq : (∑ j, if v j ∈ A then 1 else 0) + B.card = Fintype.card J := by
    have u : B.card = ∑ j, if v j ∉ A then 1 else 0 := by rw [←card_filter]
    rw [u,←sum_add_distrib]
    have t (j) : (if v j ∈ A then 1 else 0) + (if v j ∉ A then 1 else 0) = 1 := by by_cases h : v j ∈ A <;> simp [h]
    simp only [t,sum_const,card_univ,smul_eq_mul,mul_one]
  change finrank K (LinearMap.range G) ≤ visible V A + B.card at l
  omega

theorem partial_loss [DecidableEq ι] (R : Pattern m ι) (s : Fin m → K)
    (inj : Function.Injective s) (z : K) (q : ℕ) (A : Fin m → Finset ι) (D : ℕ)
    (hit : ∀ i, D ≤ ∑ a, if i ∈ A a then 1 else 0) :
    D * heightAt R s z q ≤ budget (heightAt R s z) q +
      ∑ a, visible (space R s ∅ q (s a)) (A a) := by
  classical
  obtain ⟨B,li,sub,sz,cost⟩ := graded_columns R s z q
  let p := fun j : B => j.val
  let N : Matrix ι B K := Matrix.of (fun i j => (p j i).eval z)
  obtain ⟨v,hv⟩ := pivot N li.linearIndependent
  let M : Matrix B B K[X] := Matrix.of (fun i j => p j (v i))
  have nz : M.det ≠ 0 := by
    intro h
    have u := RingHom.map_det (evalRingHom z) M
    rw [h,map_zero] at u
    exact det_witness (M.map (evalRingHom z)) hv u.symm
  have l : ∑ a, (Fintype.card B - (M.map (evalRingHom (s a))).rank) ≤
      budget (heightAt R s z) q := by
    have u := count_le_multiset (univ.image s) M.det.roots
    rw [sum_image inj.injOn] at u
    simp only [count_roots] at u
    refine (sum_le_sum (fun a _ => multiplicity_rank M nz (s a))).trans
      (u.trans ((card_roots' _).trans ((cost_det p v).trans ?_)))
    simpa only [p,← attach_eq_univ,sum_attach] using cost
  refine le_trans ?_ (Nat.add_le_add_right l _)
  rw [←sum_add_distrib,←sz,←Fintype.card_coe]
  refine le_trans (b := ∑ a, ∑ j, if v j ∈ A a then 1 else 0) ?_ ?_
  · rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => hit (v j))
  apply sum_le_sum
  intro a _
  exact partly _ _ _ v (fun j => ⟨evaluate (p j) (s a),⟨p j,sub j.property,rfl⟩,rfl⟩)

end
end Erasure

#print axioms Erasure.partial_loss
