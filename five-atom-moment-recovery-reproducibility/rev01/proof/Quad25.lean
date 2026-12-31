import Quad25Target
open Module IntermediateField Polynomial
noncomputable section
namespace F25

private theorem oneSquare25 {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : L) (c : K) (sq : x ^ 2 = algebraMap K L c) :
    finrank K (IntermediateField.adjoin K ({x} : Set L)) ∣ 2 := by
  have mon : (X ^ 2 - C c).Monic := monic_X_pow_sub_C c (by decide)
  have root : aeval x (X ^ 2 - C c) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sq, sub_self]
  have hx : IsIntegral K x := ⟨_,mon,root⟩
  have lo := minpoly.natDegree_pos hx
  have hi := natDegree_le_of_dvd (minpoly.dvd K x root) mon.ne_zero
  rw [natDegree_sub_C, natDegree_X_pow] at hi
  rw [IntermediateField.adjoin.finrank hx]
  rcases (show (minpoly K x).natDegree = 1 ∨ (minpoly K x).natDegree = 2 from by omega)
    with h|h <;> simp [h]

/-- Induct on indices, not values, so repeated generators are harmless.
The relative degree of each adjunction divides two even in characteristic two. -/
private theorem squareFinset25 {K L I : Type} [Field K] [Field L] [Algebra K L]
    (r : I → L) (hr : ∀ i, ∃ c : K, r i ^ 2 = algebraMap K L c) (s : Finset I) :
    finrank K (IntermediateField.adjoin K (r '' (s : Set I))) ∣ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot]
    exact one_dvd _
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
      ← adjoin_adjoin_left, Finset.card_insert_of_notMem hi, pow_succ]
    let E := IntermediateField.adjoin K (r '' (s : Set I))
    let F := IntermediateField.adjoin E ({r i} : Set L)
    obtain ⟨c,hc⟩ := hr i
    have rel : finrank E F ∣ 2 := oneSquare25 (r i) (algebraMap K E c)
      (hc.trans (IsScalarTower.algebraMap_apply K E L c))
    have h := mul_dvd_mul ih rel
    rw [Module.finrank_mul_finrank K E F] at h
    exact h

theorem squareTowerClaim : SquareTowerClaim := by
  intro K L I _ _ _ _ r hr E
  have h := squareFinset25 r hr Finset.univ
  rw [Finset.coe_univ, Set.image_univ, Finset.card_univ] at h
  exact ⟨FiniteDimensional.of_finrank_pos (Nat.pos_of_dvd_of_pos h
    (pow_pos (by decide) _)), h⟩

theorem quadClaim : QuadClaim := by
  intro L I _ _ _ r hr E
  obtain ⟨fd,h⟩ := squareTowerClaim r hr
  exact ⟨fd,h,Nat.Coprime.of_dvd_right h (Nat.Coprime.pow_right _ (by decide))⟩

end F25
