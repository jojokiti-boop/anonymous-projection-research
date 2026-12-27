import Pivot

namespace Erasure
noncomputable section
open Polynomial Finset Module
variable {m d : ℕ} {K ι : Type*} [Field K] [Infinite K] [Fintype ι]

def active (R : Pattern m ι) (a : Fin m) : Finset ι := by
  classical
  exact univ.filter (fun i => ∃ j, R a i j)

theorem active_iff (R : Pattern m ι) (a : Fin m) (i : ι) :
    i ∈ active R a ↔ ∃ j, R a i j := by simp [active]

def incidence (R : Pattern m ι) (i : ι) : ℕ := by
  classical
  exact ∑ a, if i ∈ active R a then 1 else 0

theorem partial_defect (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (q : ℕ) (z : K) (hz : z ∉ Set.range s) (a : Fin m) :
    visible (space R s ∅ q (s a)) (active R a) ≤ defect R s z (q+(d+1)) a := by
  obtain ⟨p,hp,sep⟩ := avoid_edges (R a) (space R s {a} d (s a)) (by
    intro u v r
    obtain ⟨p,hp,t⟩ := mob a u v r
    exact ⟨_,⟨p,hp,rfl⟩,t⟩)
  have h : finrank K (space R s ∅ (q+d) (s a)) + visible (space R s ∅ q (s a)) (active R a) ≤
      finrank K (space R s {a} (q+d) (s a)) := by
    apply gain_partial (R a) (active R a : Set ι) (fun i hi => (active_iff R a i).mp hi)
      _ _ _ (flat (notMem_empty _)) (flat (notMem_empty _)) (larger (empty_subset _) le_rfl _) p sep
    intro t ht
    rw [add_comm]
    exact times hp (larger (empty_subset _) le_rfl _ ht)
  have g := added_rank R s (q+d) a
  have l := delta_eq R s inj (q+d) z hz a
  rw [←Nat.add_assoc]
  omega

theorem partial_recurrence (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (q : ℕ) (z : K) (hz : z ∉ Set.range s) (D : ℕ)
    (hit : ∀ i, D ≤ incidence R i) :
    D * heightAt R s z q ≤
      budget (heightAt R s z) (q+(d+1)) + budget (heightAt R s z) q := by
  classical
  refine (partial_loss R s inj z q (active R) D hit).trans ?_
  rw [add_comm]
  exact Nat.add_le_add_right ((sum_le_sum (fun a _ => partial_defect R s inj mob q z hz a)).trans
    (loss_budget R s inj (q+(d+1)) z hz)) _

theorem product_hits {k D : ℕ} (R : Pattern m ι) (e : Fin (m*k) ≃ Fin m × Fin k)
    (hit : ∀ i, D ≤ incidence R i) (x : Fin k → ι) :
    D*k ≤ incidence (productGraph R e) x := by
  classical
  unfold incidence
  have eq (a : Fin (m*k)) :
      x ∈ active (productGraph R e) a ↔ x (e a).2 ∈ active R (e a).1 := by
    rw [active_iff,active_iff]
    constructor
    · rintro ⟨y,h,_⟩; exact ⟨_,h⟩
    rintro ⟨j,hj⟩
    exact ⟨Function.update x (e a).2 j,by simp [hj],fun _ h => (Function.update_of_ne h _ _).symm⟩
  rw [Fintype.sum_equiv e _ (fun p => if x p.2 ∈ active R p.1 then 1 else 0)
    (fun a => by simp [eq]),Fintype.sum_prod_type,sum_comm]
  have b : D*k = ∑ _a : Fin k, D := by simp [mul_comm]
  rw [b]
  exact sum_le_sum (fun a _ => hit (x a))

variable [Nonempty ι]

theorem block_partial (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (b : ℕ) (hit : ∀ i, b*(d+1) ≤ incidence R i) :
    2^b ≤ Fintype.card ι := by
  obtain ⟨z,hz⟩ := (Set.finite_range s).infinite_compl.nonempty
  have mono : Monotone (heightAt R s z) := fun _ _ h =>
    Submodule.finrank_mono (larger (Finset.Subset.refl _) h _)
  have g := binomial_growth _ mono (d+1) b (Nat.succ_pos _) (space_unit R s ∅ 0 z)
    (fun q => partial_recurrence R s inj mob q z hz _ hit) b le_rfl
  rw [partialBinom,Nat.sum_range_choose] at g
  exact g.trans (by simpa [heightAt] using (space R s ∅ (b*(d+1)) z).finrank_le)

theorem graded_partial (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (mob : Mobile R s d) (D : ℕ) (hit : ∀ i, D ≤ incidence R i) :
    2^D ≤ (Fintype.card ι)^(d+1) := by
  let e := (Fintype.equivFinOfCardEq (α := Fin m × Fin (d+1)) (by simp :
    Fintype.card (Fin m × Fin (d+1)) = m*(d+1))).symm
  obtain ⟨u,hu⟩ := translations s (d+1)
  let w := fun a => u (e a).2 + s (e a).1
  have hi : Function.Injective w := by
    intro a b h
    have g := hu _ _ _ _ h
    dsimp [w] at h
    rw [g] at h
    exact e.injective (Prod.ext (inj (add_left_cancel h)) g)
  have r := block_partial (productGraph R e) w hi (product_mob R e s mob u) D (product_hits R e hit)
  simpa [Fintype.card_fun] using r

end
end Erasure

#print axioms Erasure.graded_partial

