import Grid

/-!
From repeated points to a graph without isolated vertices. Labels may be
repeated arbitrarily to fill out the ambient set of 2n vertices.
-/

namespace Erasure
noncomputable section
open Polynomial Finset

variable {m n d : ℕ} {V : Type*}

theorem enumerate (S : Finset V) (non : S.Nonempty) (h : S.card ≤ n) :
    ∃ f : Fin n → V, (∀ i, f i ∈ S) ∧ ∀ v ∈ S, ∃ i, f i = v := by
  letI : Nonempty ↥S := Finset.nonempty_coe_sort.mpr non
  let u := Fintype.equivFin ↥S
  have b : Fintype.card ↥S ≤ n := by rw [Fintype.card_coe];exact h
  let e : ↥S → Fin n := fun x => Fin.castLE b (u x)
  have g : Function.Injective e := fun _ _ eq =>
    u.injective (Fin.ext (congrArg (@Fin.val n) eq))
  obtain ⟨r,t⟩ := g.hasLeftInverse
  refine ⟨fun i => (r i).val,fun i => (r i).property,?_⟩
  intro v hv
  exact ⟨e ⟨v,hv⟩,congrArg Subtype.val (t _)⟩

theorem labels (u : Fin m → V → ℝ) (X Y : Multiset V)
    (sx : X.card=n) (sy : Y.card=n) (ne : X ≠ Y)
    (eq : ∀ a, X.map (u a) = Y.map (u a)) :
    ∃ f : Fin (2*n) → V, ∀ a i, ∃ j, f i ≠ f j ∧ u a (f i)=u a (f j) := by
  classical
  let P := X-Y
  let Q := Y-X
  let S := (P+Q).toFinset
  have a : P + X ∩ Y = X := Multiset.sub_add_inter X Y
  have b : Q + X ∩ Y = Y := by rw [Multiset.inter_comm];exact Multiset.sub_add_inter Y X
  have pp : P+Q ≠ 0 := by
    intro z
    have e := congrArg Multiset.card z
    rw [Multiset.card_add,Multiset.card_zero] at e
    have p : P = 0 := Multiset.card_eq_zero.mp (by omega)
    have q : Q = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ne (a.symm.trans ((show P + X ∩ Y = Q + X ∩ Y by rw [p,q]).trans b))
  have non : S.Nonempty := by
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero pp
    exact ⟨v,Multiset.mem_toFinset.mpr hv⟩
  have count : S.card ≤ 2*n := by
    apply (Multiset.toFinset_card_le _).trans
    have ca := congrArg Multiset.card a
    have cb := congrArg Multiset.card b
    rw [Multiset.card_add] at ca cb ⊢
    omega
  have dis : Disjoint P Q := by
    apply Multiset.disjoint_left.mpr
    intro x hx hy
    have l := Multiset.count_pos.mpr hx
    have r := Multiset.count_pos.mpr hy
    unfold P at l
    unfold Q at r
    rw [Multiset.count_sub] at l r
    omega
  obtain ⟨f,mem,onto⟩ := enumerate S non count
  refine ⟨f,?_⟩
  intro t i
  have h := eq t
  have same : P.map (u t) = Q.map (u t) := by
    have e := (congrArg (Multiset.map (u t)) a).trans
      (h.trans (congrArg (Multiset.map (u t)) b).symm)
    rw [Multiset.map_add,Multiset.map_add] at e
    exact add_right_cancel e
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp (mem i)) with l|r
  · have z : u t (f i) ∈ Q.map (u t) := same ▸ Multiset.mem_map.mpr ⟨_,l,rfl⟩
    obtain ⟨v,w,g⟩ := Multiset.mem_map.mp z
    obtain ⟨j,rfl⟩ := onto v (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr w)))
    exact ⟨j,fun h => Multiset.disjoint_left.mp dis l (h.symm ▸ w),g.symm⟩
  have z : u t (f i) ∈ P.map (u t) := same.symm ▸ Multiset.mem_map.mpr ⟨_,r,rfl⟩
  obtain ⟨v,w,g⟩ := Multiset.mem_map.mp z
  obtain ⟨j,rfl⟩ := onto v (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl w)))
  exact ⟨j,fun h => Multiset.disjoint_left.mp dis (h.symm ▸ w) r,g.symm⟩

abbrev Point (d : ℕ) := Fin (d+1) → ℝ

def poly (x : Point d) : ℝ[X] := ∑ i, C (x i)*X^i.val

def row (t : ℝ) (x : Point d) := ∑ i, t^i.val * x i

theorem poly_degree (x : Point d) : (poly x).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem poly_inj : Function.Injective (poly (d := d)) := by
  have h (x : Point d) (j : Fin (d+1)) : (poly x).coeff j.val = x j := by
    rw [poly,finset_sum_coeff]
    simp only [coeff_C_mul_X_pow,Fin.val_inj]
    exact Fintype.sum_ite_eq _ _
  intro x y eq
  exact funext (fun i => by rw [← h x i,← h y i,eq])

theorem poly_eval (x : Point d) (t : ℝ) : (poly x).eval t = row t x := by
  simp only [poly,row,eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,mul_comm]

theorem realize (s : Fin m → ℝ) (X Y : Multiset (Point d))
    (sx : X.card=n) (sy : Y.card=n) (ne : X ≠ Y)
    (eq : ∀ a, X.map (row (s a)) = Y.map (row (s a))) :
    ∃ R : Pattern m (Fin (2*n)), (∀ a i, ∃ j, R a i j) ∧ Witness R s d := by
  obtain ⟨f,w⟩ := labels (fun a => row (s a)) X Y sx sy ne eq
  refine ⟨fun a i j => f i ≠ f j ∧ row (s a) (f i) = row (s a) (f j),w,
    fun i => poly (f i),⟨fun i => poly_degree _,?_⟩,fun _ _ _ h => poly_inj.ne h.1⟩
  intro a _ i j h
  rw [poly_eval,poly_eval]
  exact h.2

end
end Erasure
