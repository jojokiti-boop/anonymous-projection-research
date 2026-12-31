import GlobalP
import Tangent
noncomputable section
namespace F6.Geo
variable {m m' k n : ℕ} {x : ℝ}

def inBand (k n m : ℕ) : Prop := 2^m < (2*n)^k ∧ (2*n)^k ≤ 2^(m+1)

def admitsP (k n m : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 ≤ gainP m k t ∧
    ((2*n:ℕ):ℝ)^k < (2:ℝ)^m*(1+gainP m k t)^k

def firstP (k n m : ℕ) : Prop :=
  inBand k n m ∧ admitsP k n m ∧ Separates m k n ∧
  ∀ r j : ℕ, 1 ≤ r → r < n → inBand k r j → ¬ admitsP k r j

theorem eqRow (h : inBand k n m) (h' : inBand k n m') : m = m' := by
  rcases lt_trichotomy m m' with hlt|he|hgt
  · exact False.elim ((not_lt.mpr (h.2.trans
      (Nat.pow_le_pow_right (by decide) hlt))) h'.1)
  · exact he
  · exact False.elim ((not_lt.mpr (h'.2.trans
      (Nat.pow_le_pow_right (by decide) hgt))) h.1)

theorem excludeP (hk : 2 ≤ k) (hb : inBand k n m') (hb' : inBand k n m)
    (hx : 0 < x) (hx1 : x < 1)
    (hq : 0 ≤ 1-x-((m:ℝ)/k+1)*x^k)
    (hu : (2:ℝ)^m*(1+gainP m k x + (1-x-((m:ℝ)/k+1)*x^k))^k ≤ ((2*n:ℕ):ℝ)^k) :
    ¬ admitsP k n m' := by
  obtain rfl := eqRow hb' hb
  rintro ⟨t,ht,ht1,hp,hw⟩
  have hh := tangent_P m hk hx hx1 ht ht1
  have ht' : t^(k-1)-x^(k-1) ≤ 1 :=
    (sub_le_self _ (by positivity)).trans (pow_le_one₀ ht.le ht1.le)
  have aux := mul_le_mul_of_nonneg_left ht' hq
  rw [mul_one] at aux
  have hupp : 1+gainP m k t ≤ 1+gainP m k x+(1-x-((m:ℝ)/k+1)*x^k) := by
    linarith only [hh,aux]
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hupp _) (by positivity)).trans hu)) hw

theorem certifyP (hn : 0 < n) (hk : 2 ≤ k) (hb : inBand k n m)
    (hx : 0 < x) (hx1 : x < 1) (hp : 0 ≤ gainP m k x)
    (hw : ((2*n:ℕ):ℝ)^k < (2:ℝ)^m*(1+gainP m k x)^k)
    (hnone : ∀ r j : ℕ, 1 ≤ r → r < n → inBand k r j → ¬ admitsP k r j) :
    firstP k n m :=
  ⟨hb,⟨x,hx,hx1,hp,hw⟩,separate_P hn hk hx hx1 hp hw,hnone⟩
end F6.Geo
