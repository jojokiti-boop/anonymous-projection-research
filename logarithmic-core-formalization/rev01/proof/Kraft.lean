import Greedy
import Reserve
import Envelope
import Nullity
import RealTree

/-!
The input is combinatorial rank data. Constructing this data from a spline
module or constructing a splitting tree from a deformation remains informal.
No monotonicity, strict mass or derivative premise occurs in Profile or Certified.
-/
noncomputable section
namespace F6
open Finset Set
variable {ι : Type} [Fintype ι]

def score (k : ℕ) (D b : ι → ℕ) (t : ℝ) (v : ι) : ℝ :=
  t ^ b v * (1+t^k)^(-(D v:ℝ)/(k:ℝ))

def Profile (m k : ℕ) (D : ι → ℕ) : Prop :=
  (∀ v, D v ≤ m) ∧
  ∃ C : Finset (ι → ℕ), C.Nonempty ∧ (∀ b ∈ C, Seeds k b) ∧
    ∀ t : ℝ, 0 < t → t < 1 → ∃ b ∈ C,
      (∀ c ∈ C, ∀ z : ℝ, 0 < z → hits k D c t z ≤ hits k D b t z) ∧
      RowBudget m D b (t^k) (score k D b t)

theorem kraft_bound {k m : ℕ} {D : ι → ℕ} (hk : 0 < k) (P : Profile m k D)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 + a^(k-1)) * (1+a^k)^(-(m:ℝ)/(k:ℝ)) ≤ ∑ v, (2:ℝ)^(-(D v:ℝ)/(k:ℝ)) := by
  obtain ⟨hD,C,⟨i,hi⟩,seed,hC⟩ := P
  rw [← branch_one k D i]
  refine envelope_end C (branch k D) ha ha1 (branch_continuous k D)
     (fun b hb => initial hD (seed b hb) ha ha1) ?_ i hi
  intro t ht
  have ht0 := ha.trans ht.1
  obtain ⟨b,hb,hr,hu⟩ := hC t ht0 ht.2
  refine ⟨b, hb, fun c hc => greedy ht0 ht.2 (hr c hc), slope hk ht0 ?_⟩
  have hw (v : ι) : 0 < score k D b t v := by unfold score; positivity
  exact rows (pow_pos ht0 k) hw hu

theorem kraft_strict {k m : ℕ} {D : ι → ℕ} (hk : 2 ≤ k) (P : Profile m k D) :
    1 < ∑ v, (2:ℝ)^(-(D v:ℝ)/(k:ℝ)) := by
  let a := 1 / (2*((m:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have half : a ≤ 1/2 := by
    unfold a
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])
  have hm : (m:ℝ)*a ≤ (k:ℝ)/2 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hma : (m:ℝ)*a ≤ 1/2 := by
      unfold a
      field_simp
      linarith
    linarith
  exact (reserve hk ha half hm).trans_le (kraft_bound (by omega) P ha (by linarith))

namespace Transfer
inductive Certified (m k : ℕ) : Rows → Leaves → Bool → Prop
  | leaf {P I : Rows} (hn : I.Nodup) (hc : I ⊆ P) : Certified m k P [I] false
  | split {P : Rows} (C : List Child)
      (prof : Profile m k (fun i : Fin C.length => (C.get i).rows.length))
      (kids : ∀ c ∈ C, Certified m k (P ++ c.rows) c.leaves c.splits) :
      Certified m k P (C.flatMap Child.leaves) true

theorem realize {k m : ℕ} {P : Rows} {L : Leaves} {s : Bool}
    (hk : 2 ≤ k) (T : Certified m k P L s) : Tree (dyadic k) P L s := by
  induction T with
  | leaf hn hc => exact Tree.leaf hn hc
  | split C prof _ ih => exact split_indexed C (kraft_strict hk prof) ih

theorem heterogeneous {k m : ℕ} {L : Leaves}
    (hk : 2 ≤ k) (T : Certified m k [] L true) :
    1 < (L.map (fun I => (2:ℝ) ^ (-(I.length:ℝ)/(k:ℝ)))).sum :=
  real_strict (realize hk T)

theorem no_collision {k m n : ℕ} {L : Leaves} (hk : 2 ≤ k)
    (hbound : (2*n)^k ≤ 2^m) (hlen : L.length ≤ 2*n)
    (hall : ∀ I ∈ L, I.length = m) (T : Certified m k [] L true) : False :=
  endpoint (by omega) hbound hlen hall (realize hk T)
end Transfer
end F6
