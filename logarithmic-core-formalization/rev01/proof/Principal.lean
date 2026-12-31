import Scan
import Eval02

/-! The evaluated triangular columns are columns of the specified
filtered space, at every positive threshold at which their leader survives.
Thus the concrete square nullities also pay for rank lost on restriction. -/
noncomputable section
namespace F6.Scan
open Module Polynomial Finset
variable {K ι : Type} [Field K] [DecidableEq ι] {m : ℕ}
  {x : ℝ} {y : ι → ℝ} {s : Fin m → K} {B : Fin m → ι → ι → Prop}
  {b : ι → ℕ} {P : Priority ι}

def unitTerm (a : Key ι) (d : K) (u : ι) : K[X] :=
  monomial a.2 (if u = a.1 then d else 0)

theorem term_eval (a : Key ι) (d t : K) (u : ι) :
    (unitTerm a d u).eval t =
    ((d * t^a.2) • (Pi.single a.1 (1:K) : ι → K)) u := by
  by_cases hu : u = a.1 <;> simp [unitTerm,hu]

theorem term_support (a : Key ι) (d : K) (u : ι) (j : ℕ)
    (h : score y x (u,j) < score y x a) : (unitTerm a d u).coeff j = 0 := by
  by_cases he : a.2 = j
  · have hu : u ≠ a.1 := by
      intro h'
      exact h.ne (congrArg (score y x) (Prod.ext h' he.symm))
    simp [unitTerm,hu]
  · simp [unitTerm,coeff_monomial,he]

variable (T : ι → Finset (Key ι)) (c : ι → Key ι → K)

def polynomialCol (b : ι → ℕ) (v u : ι) : K[X] :=
  unitTerm (v,b v) 1 u - ∑ a ∈ T v, unitTerm a (c v a) u

theorem col_eval (i : Fin m) (v u : ι) :
    (polynomialCol T c b v u).eval (s i) = evalCol s b T c i v u := by
  unfold polynomialCol evalCol
  rw [eval_sub,eval_finset_sum]
  simp only [term_eval,one_mul,Pi.sub_apply,sum_apply]

theorem col_mem
    (hs : ∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p)
    (hlt : ∀ v, ∀ a ∈ T v, ∀ j, P.r (shift a j) < P.r (shift (v,b v) j))
    (hc : ∀ v, (∑ a ∈ T v, c v a • column s B a) = column s B (v,b v))
    (v : ι) {z : ℝ} (hv : z ≤ x^b v * y v) :
    polynomialCol T c b v ∈ Space.F y x z s B := by
  refine ⟨?_,?_⟩
  · intro u j h
    by_contra! bad
    have hz : score y x (u,j) < score y x (v,b v) := lt_of_lt_of_le bad hv
    apply h
    unfold polynomialCol
    rw [coeff_sub,finset_sum_coeff,term_support _ _ _ _ hz]
    have h0 (a) (ha : a ∈ T v) : (unitTerm a (c v a) u).coeff j = 0 := by
      have hle : P.r a ≤ P.r (v,b v) := (hlt v a ha 0).le
      exact term_support _ _ _ _ (hz.trans_le (hs _ _ hle))
    rw [sum_eq_zero h0, sub_zero]
  · intro i u w he
    rw [col_eval,col_eval]
    exact respects s B b T c hc i v u w he

/-- The square restriction of the evaluated triangular columns. -/
def square (s : Fin m → K) (b : ι → ℕ) (i : Fin m) (J : Finset ι) :
    (J → K) →ₗ[K] (J → K) where
  toFun z := ∑ v : J, z v • (fun u : J => evalCol s b T c i v u)
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,mul_smul]

theorem square_range (i : Fin m) (J : Finset ι) (v : J) :
    (fun u : J => evalCol s b T c i v u) ∈ LinearMap.range (square T c s b i J) := by
  refine ⟨Pi.single v 1,?_⟩
  change (∑ w : J, (Pi.single v (1:K) : J → K) w • (fun u : J => evalCol s b T c i w u)) = _
  simp [Pi.single_apply,ite_smul]

variable [Fintype ι]

theorem principal (hb : Scanned K (column s B) P b)
    (hs : ∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p) :
    ∃ z : Fin m → Finset ι → ℕ, Presentation s b z ∧
      ∀ i z0, 0 < z0 →
        let J := univ.filter (fun v => z0 ≤ x^b v * y v)
        J.card ≤ z i J + finrank K (LinearMap.range (Space.ev y x z0 s B i J)) := by
  classical
  choose T' c' ht hc using tails hb
  have hlt (v) (a) (ha : a ∈ T' v) := (ht v a ha).2
  let R := square T' c' s b
  refine ⟨fun i J => finrank K (LinearMap.ker (R i J)),
    presentation s b T' c' P hlt R (square_range T' c'),?_⟩
  intro i z0 _
  let J := univ.filter (fun v => z0 ≤ x^b v * y v)
  have inc : LinearMap.range (R i J) ≤ LinearMap.range (Space.ev y x z0 s B i J) := by
    rintro _ ⟨a,rfl⟩
    change (∑ v : J, a v • (fun u : J => evalCol s b T' c' i v u)) ∈ _
    apply Submodule.sum_mem
    intro v _
    apply Submodule.smul_mem
    have hv : z0 ≤ x^b v.val * y v.val := (mem_filter.mp v.property).2
    refine ⟨⟨_,col_mem T' c' hs hlt hc v hv⟩,?_⟩
    funext u
    exact col_eval T' c' i v u
  have hm := Submodule.finrank_mono inc
  have hd := (R i J).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at hd
  change J.card ≤ finrank K (LinearMap.ker (R i J)) + finrank K (LinearMap.range (Space.ev y x z0 s B i J))
  omega

end F6.Scan
