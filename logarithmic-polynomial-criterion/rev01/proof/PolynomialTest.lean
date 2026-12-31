import PrimitiveGap
import PolySlope
noncomputable section
namespace F6.Geo
open Lift Finset
variable {k m n : ℕ} {T : ℝ}
theorem polynomial_good (N : ℕ) (hk : 2 ≤ k) (ht : 0 < T) (ht2 : T ≤ 1/2)
    (hz : 1+T^(k-1) ≤ 2*(1+T^k)^(-(m:ℝ)/(k:ℝ))) (hp : 0 ≤ gainP m k T) :
    Good m k N (Fr m k) (base k) 0 (gainP m k T) := by
  refine ⟨(base_pos k).le,base_le k,le_rfl,pow_nonneg (base_pos k).le _,hp,?_⟩
  intro s hs U hu _ hd
  rw [zero_sum hu,mass,← sum_coe_sort]
  simp_rw [base_pow]
  exact primitive_bound hk (moment hs hk U hu hd).1 ht ht2
    (fun _ hx hx2 _ _ hD hj hjk => poly_slope hk hx hx2 hj hjk hD) hz

theorem separate_polynomial (hn : 0 < n) (hk : 2 ≤ k) (ht : 0 < T) (ht2 : T ≤ 1/2)
    (hz : 1+T^(k-1) ≤ 2*(1+T^k)^(-(m:ℝ)/(k:ℝ))) (hp : 0 ≤ gainP m k T)
    (test : ((2*n:ℕ):ℝ)*(base k)^m < 1+gainP m k T) : Separates m k n := by
  apply use_gain hk (polynomial_good (2*n) hk ht ht2 hz hp)
  rwa [zero_sum (by omega)]

end F6.Geo
