import Scan
import Space

/-!
# Exact rank jump for the score-filtered spline module

For a positive threshold the allowed monomial set is finite. The greedy
scan computes the rank of the equality map restricted to its span, and a
finite telescope computes the jump across one multiplication by X.
-/
noncomputable section
namespace F6.Space
open Polynomial Finset Module Submodule Scan
variable {K ι : Type} [Field K] [DecidableEq ι]
  {m : ℕ} {y : ι → ℝ} {x z : ℝ} {s : Fin m → K} {B : Fin m → ι → ι → Prop}
  {P : Scan.Priority ι} {b : ι → ℕ}

def atom (K : Type) [Field K] (p : Key ι) : ι → K[X] :=
  fun v => if v = p.1 then X ^ p.2 else 0

theorem atom_coeff (p q : Key ι) :
    (atom K p q.1).coeff q.2 = if q = p then 1 else 0 := by
  rcases p with ⟨v,j⟩
  rcases q with ⟨u,l⟩
  by_cases hu : u = v
  · subst u
    simp [atom,coeff_X_pow]
  · simp [atom,hu]

theorem atom_sum (S : Finset (Key ι)) (f : Key ι → K) (q : Key ι) :
    ((∑ p ∈ S, f p • atom K p) q.1).coeff q.2 =
      if q ∈ S then f q else 0 := by
  simp only [sum_apply,finset_sum_coeff,Pi.smul_apply,coeff_smul,atom_coeff,smul_eq_mul]
  simp [mul_ite]

theorem atom_rank (S : Finset (Key ι)) :
    finrank K (span K (atom K '' (S : Set (Key ι)))) = S.card := by
  have hi : LinearIndepOn K (atom K) (S : Set (Key ι)) := by
    rw [linearIndepOn_iff']
    intro T f _ h q hq
    have hc := atom_sum T f q
    rw [h] at hc
    simpa [hq] using hc.symm
  rw [Set.image_eq_range,finrank_span_eq_card hi]
  exact Fintype.card_coe _

theorem mem_atom_span (S : Finset (Key ι)) (f : ι → K[X]) :
    f ∈ span K (atom K '' (S : Set (Key ι))) ↔
      ∀ p : Key ι, (f p.1).coeff p.2 ≠ 0 → p ∈ S := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨p,hp,rfl⟩ := hg
      intro q hq
      by_cases he : q = p
      · subst q; exact hp
      · simp [atom_coeff,he] at hq
    | zero => simp
    | add f g _ _ hf hg =>
      intro p hp
      by_cases h : (f p.1).coeff p.2 = 0
      · exact hg p (by simpa [h] using hp)
      · exact hf p h
    | smul a f _ hf =>
      intro p hp
      apply hf p
      intro h
      simp [h] at hp
  · intro h
    let g (p : Key ι) := (f p.1).coeff p.2
    have he : (∑ p ∈ S, g p • atom K p) = f := by
      funext v
      apply Polynomial.ext
      intro j
      have eq := atom_sum S g (v,j)
      by_cases hm : (v,j) ∈ S
      · simpa [hm,g] using eq
      have hz : (f v).coeff j = 0 := by_contra (fun hne => hm (h (v,j) hne))
      simpa [hm,hz] using eq
    rw [← he]
    apply Submodule.sum_mem
    exact fun p hp => Submodule.smul_mem _ _ (subset_span ⟨p,hp,rfl⟩)

def constraints (s : Fin m → K) (B : Fin m → ι → ι → Prop) :
    (ι → K[X]) →ₗ[K] (Edge B → K) where
  toFun f e := (f e.u).eval (s e.i) - (f e.v).eval (s e.i)
  map_add' f g := by ext e; simp; ring
  map_smul' a f := by ext e; simp [← Polynomial.C_mul',mul_sub]

theorem constraints_atom (p : Key ι) :
    constraints s B (atom K p) = Scan.column s B p := by
  funext e
  simp only [constraints,LinearMap.coe_mk,AddHom.coe_mk,atom,column,sign,mul_sub]
  congr 1
  · by_cases hu : p.1 = e.u <;> simp [hu,eq_comm]
  · by_cases hv : p.1 = e.v <;> simp [hv,eq_comm]

omit [DecidableEq ι] in
theorem mem_ker_constraints (f : ι → K[X]) :
    f ∈ LinearMap.ker (constraints s B) ↔
      ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i v w he
    exact sub_eq_zero.mp (congrFun h ⟨i,v,w,he⟩)
  · intro h
    funext e
    exact sub_eq_zero.mpr (h _ _ _ e.h)

omit [DecidableEq ι] in
theorem cutoff_exists (hy : ∀ v, 0 < y v) (hx1 : x < 1) (hz : 0 < z) :
    ∃ n : ι → ℕ, ∀ v, x^(n v)*y v < z := by
  choose n hn using fun v => exists_pow_lt_of_lt_one (div_pos hz (hy v)) hx1
  exact ⟨n,fun v => (lt_div_iff₀ (hy v)).mp (hn v)⟩

variable [Fintype ι]

theorem complete_cut (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1)
    {n : ι → ℕ} (hn : ∀ v, x^(n v)*y v < z) (p : Key ι) :
    p ∈ cut y x z n ↔ z ≤ Scan.score y x p := by
  rw [in_cut]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra! hge
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx1.le hge) (hy p.1).le
  exact h.not_gt (he.trans_lt (hn p.1))

theorem space_eq (s : Fin m → K) (B : Fin m → ι → ι → Prop)
    (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1)
    {n : ι → ℕ} (hn : ∀ v, x^(n v)*y v < z) :
    F y x z s B = span K (atom K '' (cut y x z n : Set (Key ι))) ⊓
      LinearMap.ker (constraints s B) := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_inf,mem_atom_span,mem_ker_constraints]
  simp only [complete_cut hy hx hx1 hn]
  exact ⟨fun h => ⟨fun p => h.1 p.1 p.2,h.2⟩,
    fun h => ⟨fun v j => h.1 (v,j),h.2⟩⟩

theorem finite_space (s : Fin m → K) (B : Fin m → ι → ι → Prop)
    (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    Module.Finite K (F y x z s B) := by
  obtain ⟨n,hn⟩ := cutoff_exists hy hx1 hz
  let U := span K (atom K '' (cut y x z n : Set (Key ι)))
  letI : Module.Finite K U :=
    Module.Finite.span_of_finite K ((cut y x z n).finite_toSet.image (atom K))
  have h : F y x z s B ≤ U := (space_eq s B hy hx hx1 hn).le.trans inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem cut_span (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1)
    {n : ι → ℕ} (hn : ∀ v, x^(n v)*y v < z)
    (hb : Scanned K (column s B) P b)
    (hs : ∀ p q, P.r p ≤ P.r q → Scan.score y x q ≤ Scan.score y x p) :
    span K (column s B '' (cut y x z n : Set (Key ι))) =
      span K (column s B '' (cut y x z b : Set (Key ι))) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have hz := ((in_cut y x z p).mp hp).2
    apply span_mono _ (reduce_all hb p)
    exact Set.image_mono (fun u hu => (in_cut y x z u).mpr ⟨hu.1,hz.trans (hs u p hu.2)⟩)
  · apply span_mono
    exact Set.image_mono (fun p hp =>
      (complete_cut hy hx hx1 hn p).mpr (((in_cut y x z p).mp hp).2))

theorem dimension_count (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1)
    {n : ι → ℕ} (hn : ∀ v, x^(n v)*y v < z)
    (hb : Scanned K (column s B) P b)
    (hs : ∀ p q, P.r p ≤ P.r q → Scan.score y x q ≤ Scan.score y x p) :
    (cut y x z b).card + finrank K (F y x z s B) = (cut y x z n).card := by
  let U := span K (atom K '' (cut y x z n : Set (Key ι)))
  letI : Module.Finite K U :=
    Module.Finite.span_of_finite K ((cut y x z n).finite_toSet.image (atom K))
  have hr := ((constraints s B).domRestrict U).finrank_range_add_finrank_ker
  have he : (constraints s B) ∘ (atom K) = column s B := funext constraints_atom
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype] at hr
  unfold U at hr
  rw [Submodule.map_span,← Set.image_comp] at hr
  rw [he,cut_span hy hx hx1 hn hb hs,cut_rank y x z (independent hb),
    ← space_eq s B hy hx hx1 hn,atom_rank] at hr
  exact hr

theorem cut_telescope (y : ι → ℝ) (z : ℝ) (hx : 0 < x) (b : ι → ℕ) :
    (cut y x z b).card + (univ.filter (fun v => z ≤ x^(b v)*y v)).card =
    (cut y x (z/x) b).card + (univ.filter (fun v => z ≤ y v)).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,Nat.cast_add,← count_card,← count_card,← sum_boole,← sum_boole]
  unfold Restart.count
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  let f := fun j : ℕ => if z ≤ x^j * y v then (1:ℝ) else 0
  have h := (sum_range_succ f (b v)).symm.trans (sum_range_succ' f (b v))
  simpa only [f,pow_succ',mul_assoc,pow_zero,one_mul,div_le_iff₀' hx] using h

theorem jump (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z)
    (hb : Scanned K (column s B) P b)
    (hs : ∀ p q, P.r p ≤ P.r q → Scan.score y x q ≤ Scan.score y x p) :
    finrank K (F y x z s B) = finrank K (F y x (z/x) s B) +
      (univ.filter (fun v => z ≤ x^(b v)*y v)).card := by
  obtain ⟨n,hn⟩ := cutoff_exists hy hx1 hz
  have hz' : z ≤ z/x := (le_div_iff₀ hx).mpr (mul_le_of_le_one_right hz.le hx1.le)
  have h0 := dimension_count hy hx hx1 hn hb hs
  have h1 := dimension_count hy hx hx1 (n:=n) (fun v => (hn v).trans_le hz') hb hs
  have h2 := cut_telescope y z hx b
  have h3 := cut_telescope y z hx n
  have h4 : (univ.filter (fun v => z ≤ x^(n v)*y v)) = ∅ :=
    filter_eq_empty_iff.mpr (fun v _ => (hn v).not_ge)
  rw [h4,card_empty] at h3
  omega

end F6.Space
