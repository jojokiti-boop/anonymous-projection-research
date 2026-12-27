import Weighted
import Mathlib.Data.Nat.Log

namespace Erasure
noncomputable section
open Finset

def count6 (n d : ℕ) := Nat.clog 2 ((2*n)^(d+1))

theorem count6_pos (n d : ℕ) (hn : 0 < n) : 0 < count6 n d :=
  Nat.clog_pos (by omega) (Nat.one_lt_pow (by omega) (by omega))

theorem count6_cut (n d : ℕ) : (2*n)^(d+1) ≤ 2^(count6 n d) :=
  Nat.le_pow_clog (by omega) _

theorem count6_dim (n d : ℕ) (hn : 0 < n) : d+1 ≤ count6 n d := by
  have h := (Nat.pow_le_pow_left (show 2 ≤ 2*n by omega) (d+1)).trans (count6_cut n d)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem graded_log_count (n d : ℕ) (hn : 0 < n) :
    ∃ t : Fin (Nat.clog 2 ((2*n)^(d+1))) → ℕ, Function.Injective t ∧
      (∀ i, 0 < t i ∧ t i ≤ count6 n d * boxWidth (count6 n d) (2*n) d) ∧
      ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card = n → Y.card = n →
      (∀ a, X.map (fun x => ∑ i, (t a:ℝ)^i.val * x i) =
            Y.map (fun x => ∑ i, (t a:ℝ)^i.val * x i)) → X = Y :=
  graded_literal _ n d (count6_pos n d hn) (count6_cut n d)

theorem signed_log_count (n d : ℕ) (hn : 0 < n) :
    ∃ t : Fin (Nat.clog 2 ((2*n)^(d+1))) → ℕ, Function.Injective t ∧
      (∀ i, 0 < t i ∧ t i ≤ count6 n d * boxWidth (count6 n d) (2*n) d) ∧
      ∀ P Q : (Fin (d+1) → ℝ) →₀ ℝ, P.support.card ≤ n → Q.support.card ≤ n →
      (∀ a, Finsupp.mapDomain (fun x => ∑ i, (t a:ℝ)^i.val * x i) P =
            Finsupp.mapDomain (fun x => ∑ i, (t a:ℝ)^i.val * x i) Q) → P = Q := by
  obtain ⟨t,inj,b,h⟩ := weighted_literal (G := ℝ) (count6 n d) n d _ (count6_pos n d hn) (count6_cut n d)
  exact ⟨t,inj,b,fun P Q p q eq => h univ (by simp) P Q p q (fun a _ => eq a)⟩

universe u

theorem universal_unique (n d : ℕ) (hn : 0 < n) :
    ∃ t : Fin (count6 n d) → ℕ, Function.Injective t ∧
      (∀ i, 0 < t i ∧ t i ≤ count6 n d * boxWidth (count6 n d) (2*n) d) ∧
    ∀ (G : Type u) [AddCommGroup G] (P Q : Point d →₀ G),
      P.support.card ≤ n → Q.support.card ≤ n → scan (frame t) P = scan (frame t) Q → P = Q := by
  obtain ⟨t,inj,w,h⟩ := isolating_frame (count6 n d) (2*n) d
  refine ⟨t,inj,w,?_⟩
  intro G inst P Q p q eq
  exact unique_weight _ (h _ (count6_pos n d hn) (count6_cut n d)) univ
    (by simp) P Q p q (fun a _ => congrFun eq a)

end
end Erasure
#print axioms Erasure.graded_log_count
#print axioms Erasure.signed_log_count
#print axioms Erasure.universal_unique
