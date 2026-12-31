import Scan
import Pairs
noncomputable section
namespace F6.Pairs
open Module Finset Submodule Polynomial
open scoped Classical
variable {K V : Type} [Field K] [Fintype V] {m : ℕ}
    (B : Fin m → V → V → Prop) (hB : ∀ i, Equivalence (B i))
set_option maxHeartbeats 700000

abbrev Stars := Σ i : Fin m, Σ v : V, ↥(univ.filter (fun w => v ≠ w ∧ center B hB i v = w))
theorem stars_card : Fintype.card (Stars B hB) = ∑ i, loss B hB i := by
  simp only [Stars,Fintype.card_sigma,Fintype.card_coe,← arms_eq_loss,arm,sum_boole,Nat.cast_id]

def readStar (z : Stars B hB → K) (i : Fin m) (v : V) : K :=
  if h : v ≠ center B hB i v then z ⟨i,v,center B hB i v,mem_filter.mpr ⟨mem_univ _,h,rfl⟩⟩ else 0

def starMap (K : Type) [Field K] : (Stars B hB → K) →ₗ[K] (Scan.Edge B → K) where
  toFun z e := readStar B hB z e.i e.u - readStar B hB z e.i e.v
  map_add' z w := by
    funext e
    simp only [readStar,Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    funext e
    simp only [readStar,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

variable [DecidableEq V]
theorem from_star (s : Fin m → K) (a : Scan.Key V) :
    Scan.column s B a ∈ LinearMap.range (starMap B hB K) := by
  let f (i : Fin m) (v : V) : K := s i ^ a.2 * (if a.1 = v then 1 else 0)
  let z : Stars B hB → K := fun w => f w.1 w.2.1 - f w.1 w.2.2.val
  have he (i : Fin m) (v : V) :
      readStar B hB z i v = f i v - f i (center B hB i v) := by
    unfold readStar
    split
    · rfl
    · rename_i h
      rw [not_ne_iff.mp h, fixed,sub_self]
  refine ⟨z,?_⟩
  funext e
  change readStar B hB z e.i e.u - readStar B hB z e.i e.v = _
  rw [he,he,same B hB e.h,sub_sub_sub_cancel_right]
  simp only [Scan.column,Scan.sign,f,mul_sub]

theorem size_bound (s : Fin m → K) {b : V → ℕ}
    (h : Scan.Independent K (Scan.column s B) b) :
    ∑ v, b v ≤ ∑ i, loss B hB i := by
  let y : V → ℝ := fun _ => 1
  let S := Scan.cut y 1 1 b
  have ct : S.card = ∑ v, b v := by
    have h0 := Scan.count_card y 1 1 b
    simp [y,Restart.count] at h0
    exact_mod_cast h0.symm
  let f := starMap B hB K
  have inc : span K (Scan.column s B '' (S : Set (Scan.Key V))) ≤ LinearMap.range f := by
    apply span_le.mpr
    rintro _ ⟨a,_,rfl⟩
    exact from_star B hB s a
  have hm := Submodule.finrank_mono inc
  rw [Scan.cut_rank y 1 1 h] at hm
  have hr := LinearMap.finrank_range_le f
  rw [finrank_pi,stars_card] at hr
  rw [← ct]
  exact hm.trans hr

include hB in
theorem sharp_prefix {d : ℕ} (s : Fin m → K) (hs : Function.Injective s)
    (f : V → K[X]) (hf : Function.Injective f) (deg : ∀ v, (f v).natDegree ≤ d)
    (hmatch : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (b : V → ℕ) (e : Fin (Fintype.card V) ≃ V) (h : ∀ j, b (e j) = d*j.val)
    (free : Scan.Independent K (Scan.column s B) b) :
    (∀ i v, (block B i v).card ≤ 2) ∧
    (∀ v w, v ≠ w → meetings B v w = d) ∧
    (∀ v, incidence B v = d*(Fintype.card V - 1)) :=
  spline_saturation B hB s hs f hf deg hmatch b e h (size_bound B hB s free)
end F6.Pairs
