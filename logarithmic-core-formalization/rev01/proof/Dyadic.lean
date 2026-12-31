import GeoTree
import Scan

/-! Derivation of a dyadic finite profile from actual column scans. -/
noncomputable section
namespace F6.Scan
open Finset Polynomial
variable {K ι : Type} [Field K] {m k : ℕ} [Fintype ι] [DecidableEq ι]

theorem profile_from_budget
    (s : Fin m → K) (B : Fin m → ι → ι → Prop) (I : ι → Finset (Fin m))
    (cover : ∀ i v w, B i v w → v ≠ w → i ∈ I v ∧ i ∈ I w)
    (f : ι → K[X]) (hd : ∀ v, (f v).natDegree ≤ k-1)
    (hB : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (hi : Function.Injective f) (hk : 2 ≤ k) (hN : 2 ≤ Fintype.card ι)
    (budget : ∀ x : ℝ, 0 < x → x < 1 → ∀ y : ι → ℝ, (∀ v,0 < y v) →
       ∀ (P : Priority ι) (b : ι → ℕ), Scanned K (column s B) P b →
       (∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p) →
       RowBudget m (fun v => (I v).card) b (x^k) (fun v => x^b v * y v)) :
    Profile m k (fun v => (I v).card) := by
  classical
  let D := fun v => (I v).card
  let L := (Fintype.piFinset (fun v => range (D v + 1))).filter (Independent K (column s B))
  have mem (b) : b ∈ L ↔ b ≤ D ∧ Independent K (column s B) b := by
    simp only [L,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
    rfl
  have cap := column_cap s B I cover
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (1:ℝ)/k := one_div_pos.mpr (by linarith)
  have ha1 : (1:ℝ)/k < 1 := (div_lt_one (by linarith : (0:ℝ) < k)).mpr (by linarith)
  obtain ⟨_,b0,hle,hind,_⟩ := actual_scan (fun _ : ι => zero_lt_one)
    ha ha1 (diagonal s B) (diagonal_step s B) cap
  refine ⟨?_,L,⟨b0,(mem _).mpr ⟨hle,hind⟩⟩,?_,?_⟩
  · intro v
    simpa using card_le_univ (I v)
  · intro b hb
    obtain ⟨e,he⟩ := sorted b
    have free := prefixFree s B ((mem b).mp hb).2
    have h := Restart.ordered b e he (Restart.escape_of_messages free f hd hB hi)
    let i : Fin (Fintype.card ι) := ⟨0,by omega⟩
    let j : Fin (Fintype.card ι) := ⟨1,by omega⟩
    refine ⟨e i,e j, fun h0 => ?_, ?_, ?_⟩
    · have h1 := congrArg Fin.val (e.injective h0)
      exact Nat.zero_ne_one h1
    · exact Nat.eq_zero_of_le_zero (by simpa [i] using h i)
    · simpa [j] using h j
  · intro x hx hx1
    let y (v : ι) := (1+x^k)^(-(D v : ℝ)/(k:ℝ))
    have hy (v) : 0 < y v := by unfold y; positivity
    obtain ⟨P,b,hle,hind,hb,hs,hcount⟩ := actual_scan hy hx hx1
      (diagonal s B) (diagonal_step s B) cap
    exact ⟨b,(mem _).mpr ⟨hle,hind⟩,
      fun c hc z _ => hcount c ((mem c).mp hc).2 z, budget x hx hx1 y hy P b hb hs⟩

#check profile_from_budget
end F6.Scan
