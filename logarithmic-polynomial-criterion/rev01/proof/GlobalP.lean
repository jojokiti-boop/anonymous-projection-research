import PowerTest
import Uncapped
noncomputable section
namespace F6.Geo
open Lift Finset
variable {k m n : ℕ} {T : ℝ}
theorem uncapped_good (N : ℕ) (hk : 2 ≤ k) (ht : 0 < T) (ht1 : T < 1) (hp : 0 ≤ gainP m k T) :
    Good m k N (Fr m k) (base k) 0 (gainP m k T) := by
  refine ⟨(base_pos k).le,base_le k,le_rfl,pow_nonneg (base_pos k).le _,hp,?_⟩
  intro s hs U hu _ hd
  rw [zero_sum hu,mass,← sum_coe_sort]
  simp_rw [base_pow]
  exact uncapped hk (moment hs hk U hu hd).1 ht ht1

theorem separate_P (hn : 0 < n) (hk : 2 ≤ k) (ht : 0 < T) (ht1 : T < 1) (hp : 0 ≤ gainP m k T)
    (test : ((2*n:ℕ):ℝ)^k < (2:ℝ)^m*(1+gainP m k T)^k) : Separates m k n := by
  apply use_gain hk (uncapped_good (2*n) hk ht ht1 hp)
  rw [zero_sum (by omega)]
  exact dyadic_test hk (by positivity) test

end F6.Geo
