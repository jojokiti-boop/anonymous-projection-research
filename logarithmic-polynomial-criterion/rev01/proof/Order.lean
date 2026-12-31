import Restart
namespace F6.Restart
open Finset

/-- If deleting any j labels leaves a short dependence on the others,
a prefix-independent basis must have at least j+1 small exponents. -/
def Escape {ι : Type} (d N : ℕ) (b : ι → ℕ) : Prop :=
  ∀ S : Finset ι, S.card < N → ∃ v, v ∉ S ∧ b v ≤ d * S.card

theorem ordered {ι : Type} {N d : ℕ} (b : ι → ℕ)
    (e : Fin N ≃ ι) (he : Monotone (b ∘ e)) (hx : Escape d N b) :
    ∀ j : Fin N, b (e j) ≤ d*j.val := by
  classical
  intro j
  let s := (univ.filter (fun x : Fin N => x < j)).map e.toEmbedding
  have hc : s.card = j.val := by
    unfold s
    rw [card_map]
    rw [show (univ.filter (fun x : Fin N => x < j)) = Finset.Iio j by ext; simp]
    simp
  obtain ⟨v,hv,hb⟩ := hx s (hc ▸ j.isLt)
  obtain ⟨l,rfl⟩ := e.surjective v
  have hjl : j ≤ l := by
    by_contra! hn
    apply hv
    exact mem_map.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  rw [hc] at hb
  exact (he hjl).trans hb
end F6.Restart

namespace F6.Restart
open Finset Polynomial
variable {K ι : Type} [Field K] [Fintype ι]

-- An independent prefix admits no nonzero relation supported below its cuts.
def PrefixFree {m : ℕ} (s : Fin m → K) (B : Fin m → ι → ι → Prop) (b : ι → ℕ) : Prop :=
  ∀ p : ι → K[X], (∀ i v w, B i v w → (p v).eval (s i) = (p w).eval (s i)) →
    (∀ v, p v ≠ 0 → (p v).natDegree < b v) → ∀ v, p v = 0

theorem escape_of_messages {m d : ℕ} {s : Fin m → K} {B : Fin m → ι → ι → Prop}
    {b : ι → ℕ} (hf : PrefixFree s B b) (f : ι → K[X]) (hd : ∀ v, (f v).natDegree ≤ d)
    (hB : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i)) (hi : Function.Injective f) :
    Escape d (Fintype.card ι) b := by
  classical
  intro S hS
  let p (v : ι) := ∏ i ∈ S, (f v - f i)
  have hp (i : Fin m) (v w : ι) (h : B i v w) :
      (p v).eval (s i) = (p w).eval (s i) := by
    simp only [p, eval_prod, eval_sub, hB i v w h]
  have hd' (v : ι) : (p v).natDegree ≤ d * S.card := by
    unfold p
    clear hp
    suffices aux : ∀ T : Finset ι, (∏ j ∈ T, (f v - f j)).natDegree ≤ d * T.card from aux S
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [prod_insert hj, card_insert_of_notMem hj, Nat.mul_succ, add_comm (d*T.card)]
      exact natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_sub_le _ _ |>.trans (max_le (hd v) (hd j))) ih)
  have hx (v : ι) : p v ≠ 0 ↔ v ∉ S := by
    simp [p, Finset.prod_ne_zero_iff, sub_ne_zero, hi.eq_iff]
  by_contra! hh
  have hall : S = univ := by
    ext v
    simp only [mem_univ, iff_true]
    by_contra hv
    exact (hx v).mpr hv (hf p hp (fun w hw => (hd' w).trans_lt (hh w ((hx w).mp hw))) v)
  rw [hall,card_univ] at hS
  exact (lt_irrefl _) hS

end F6.Restart
