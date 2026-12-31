import LocalRank
import Principal
import Jump
import Deletion
noncomputable section
namespace F6
open Finset Module Polynomial
set_option maxHeartbeats 900000
variable {K ι : Type} [Field K] [Algebra ℝ K] [Fintype ι] [DecidableEq ι] {m k : ℕ}

theorem actual_budget {s : Fin m → K} (hal : AlgebraicIndependent ℝ s)
    (B : Fin m → ι → ι → Prop) (I : ι → Finset (Fin m))
    (mate : ∀ i v, i ∈ I v → ∃ x y, B i v x ∧ B i v y ∧ x ≠ y)
    (f : ι → K[X]) (hd : ∀ v, (f v).natDegree ≤ k-1)
    (hB : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (hi : Function.Injective f) (hk : 2 ≤ k)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (y : ι → ℝ) (hy : ∀ v,0 < y v)
    (P : Scan.Priority ι) (b : ι → ℕ) (hb : Scan.Scanned K (Scan.column s B) P b)
    (hs : ∀ p q, P.r p ≤ P.r q → Scan.score y x q ≤ Scan.score y x p) :
    RowBudget m (fun v => (I v).card) b (x^k) (fun v => x^b v * y v) := by
  classical
  obtain ⟨z,hp,hr⟩ := Scan.principal hb hs
  refine ⟨fun i v => if i ∈ I v then 1 else 0,z,?_,?_,?_⟩
  · intro v
    simp
  · intro J
    obtain ⟨R,r,T,c,hz,ht,he⟩ := hp J
    simp_rw [hz]
    have h := triangular_budget s hal.injective R (fun v => b v) r T c ht he
    rw [← Finset.sum_attach J b]
    exact h

  · intro t ht i
    let S := univ.filter (fun v => t ≤ x^b v * y v)
    let T := univ.filter (fun v => t ≤ x^k * (x^b v * y v))
    let A : ι → Prop := fun v => i ∈ I v
    have hT : univ.filter (fun v => t/x^k ≤ x^b v * y v) = T := by
      ext v
      simp [T,div_le_iff₀' (pow_pos hx k)]
    have h1 := hr i t ht
    have h2 := hr i (t/x^k) (by positivity)
    dsimp only at h1 h2
    rw [hT] at h2
    haveI := Space.finite_space s B hy hx hx1 ht
    haveI := Space.finite_space s B hy hx hx1 (show 0 < t/x by positivity)
    haveI := Space.finite_space s B hy hx hx1 (show 0 < t/x^k by positivity)
    have h3 := Space.jump hy hx hx1 ht hb hs
    obtain ⟨q,hq,hm,hmob⟩ := deletion_mobile s hal f hi i B A hB (mate i)
    have h4 := Space.rank_pair i q hx hx1 hy (fun v => (hq v).trans (hd v)) hk hm
      (z:=t) S T A hmob
    have h5 := T.filter_card_add_filter_neg_card_eq_card A
    change (∑ v ∈ T, if i ∈ I v then 1 else 0) ≤ z i S + z i T
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    change (T.filter A).card ≤ z i S + z i T
    dsimp only [S,T,A] at *
    omega
end F6
