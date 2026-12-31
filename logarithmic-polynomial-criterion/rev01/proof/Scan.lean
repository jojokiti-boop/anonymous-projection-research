import Order
import Cokernel
import Assembly
import Rigid

/-! Greedy scan of the actual columns of a linear constraint operator.
The index set is infinite, but ranks are natural numbers and the linear
recurrence makes all columns at and above the cap redundant. -/
noncomputable section
namespace F6.Scan
open Finset Module Submodule
variable {K ι E : Type} [Field K] [AddCommGroup E] [Module K E]

abbrev Key (ι : Type) := ι × ℕ

def shift (p : Key ι) (j : ℕ) : Key ι := (p.1,p.2+j)

structure Priority (ι : Type) where
  r : Key ι → ℕ
  inj : Function.Injective r
  step : ∀ v, StrictMono (fun j => r (v,j))
  move : ∀ a b, r a < r b → ∀ j, r (shift a j) < r (shift b j)

variable (K) (C : Key ι → E) (P : Priority ι)

/-- The test is against *all* earlier columns. -/
def skip (a : Key ι) : Prop :=
  C a ∈ span K (C '' {p | P.r p < P.r a})

def Independent (b : ι → ℕ) : Prop :=
  LinearIndepOn K C {p | p.2 < b p.1}

def Scanned (b : ι → ℕ) : Prop :=
  ∀ p : Key ι, p.2 < b p.1 ↔ ¬skip K C P p

def Cap (D : ι → ℕ) : Prop :=
  ∀ v, C (v,D v) ∈ span K (C '' {p | p.1 = v ∧ p.2 < D v})

variable {K C P}
variable {b c D : ι → ℕ}

theorem skip_step (A : E →ₗ[K] E) (hA : ∀ p, A (C p) = C (shift p 1))
    {p : Key ι} (h : skip K C P p) : skip K C P (shift p 1) := by
  unfold skip at *
  rw [← hA]
  apply span_mono _ (apply_mem_span_image_of_mem_span A h)
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨shift q 1,P.move q p hq 1,(hA q).symm⟩

theorem scan_exists (P : Priority ι) (A : E →ₗ[K] E) (hA : ∀ p, A (C p) = C (shift p 1))
    (cap : Cap K C D) : ∃ b : ι → ℕ, b ≤ D ∧ Scanned K C P b := by
  classical
  have top (v : ι) : skip K C P (v,D v) := by
    apply span_mono _ (cap v)
    rintro _ ⟨⟨w,j⟩,⟨hw,hj⟩,rfl⟩
    change w = v at hw
    subst w
    exact ⟨(v,j), P.step v hj, rfl⟩
  have ex (v : ι) : ∃ j, skip K C P (v,j) := ⟨D v,top v⟩
  let b (v : ι) := Nat.find (ex v)
  refine ⟨b,fun v => Nat.find_min' (ex v) (top v),?_⟩
  rintro ⟨v,j⟩
  change j < b v ↔ ¬skip K C P (v,j)
  refine ⟨fun h => Nat.find_min (ex v) h,fun hn => ?_⟩
  by_contra! h
  apply hn
  clear hn
  induction j, h using Nat.le_induction with
  | base => exact Nat.find_spec (ex v)
  | succ j _ ih => exact skip_step (p := (v,j)) (P := P) A hA ih

theorem independent (hb : Scanned K C P b) : Independent K C b := by
  classical
  apply linearIndepOn_of_finite
  intro s hs fin
  suffices aux : ∀ t : Finset (Key ι), ↑t ⊆ {p : Key ι | p.2 < b p.1} → LinearIndepOn K C (↑t) by
    simpa using aux fin.toFinset (by simpa using hs)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    rcases t.eq_empty_or_nonempty with h|h
    · subst t; simp
    obtain ⟨a,ha,hm⟩ := exists_max_image t P.r h
    have he := erase_ssubset ha
    have hi := ih (t.erase a) he ((coe_subset.mpr he.1).trans ht)
    rw [← insert_erase ha,coe_insert]
    apply hi.insert
    intro hc
    apply ((hb a).mp (ht ha))
    apply span_mono _ hc
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨hne,hm'⟩ := mem_erase.mp hu
    exact ⟨u, lt_of_le_of_ne (hm u hm') (P.inj.ne hne),rfl⟩

theorem reduce_all (hb : Scanned K C P b) (p : Key ι) :
    C p ∈ span K (C '' {u | u.2 < b u.1 ∧ P.r u ≤ P.r p}) := by
  suffices aux : ∀ n, ∀ a, P.r a = n →
      C a ∈ span K (C '' {u | u.2 < b u.1 ∧ P.r u ≤ n}) from aux _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a he
    by_cases h : skip K C P a
    · apply span_le.mpr _ (show C a ∈ span K (C '' {p | P.r p < P.r a}) from h)
      rintro _ ⟨q,hq,rfl⟩
      have lt : P.r q < n := (show P.r q < P.r a from hq).trans_eq he
      apply span_mono _ (ih _ lt q rfl)
      exact Set.image_mono (fun u hu => ⟨hu.1,hu.2.trans lt.le⟩)
    · exact subset_span ⟨a,⟨(hb a).mpr h,he.le⟩,rfl⟩

theorem tails (hb : Scanned K C P b) (v : ι) :
    ∃ (T : Finset (Key ι)) (c : Key ι → K),
      (∀ a ∈ T, a.2 < b a.1 ∧ ∀ j, P.r (shift a j) < P.r (shift (v,b v) j)) ∧
      (∑ a ∈ T, c a • C a) = C (v,b v) := by
  classical
  obtain ⟨s,hs,f,hf⟩ := (mem_span_image_iff_exists_fun K).mp (reduce_all hb (v,b v))
  let c (a : Key ι) := if h : a ∈ s then f ⟨a,h⟩ else 0
  refine ⟨s,c,?_,?_⟩
  · intro a ha
    obtain ⟨h1,h2⟩ := hs ha
    refine ⟨h1,P.move _ _ (lt_of_le_of_ne h2 ?_)⟩
    intro e
    have he := P.inj e
    subst a
    exact lt_irrefl _ h1
  · rw [← s.sum_coe_sort (fun a => c a • C a)]
    simpa only [c,dif_pos (Subtype.property _)] using hf

section Counts
variable [Fintype ι] [DecidableEq ι]
variable (y : ι → ℝ) (x z : ℝ)

def score (p : Key ι) := x^p.2 * y p.1

def cut (b : ι → ℕ) : Finset (Key ι) :=
  univ.biUnion (fun v => ((range (b v)).filter (fun j => z ≤ x^j * y v)).image (Prod.mk v))

@[simp] theorem in_cut (p : Key ι) :
    p ∈ cut y x z b ↔ p.2 < b p.1 ∧ z ≤ score y x p := by
  rcases p with ⟨v,j⟩
  simp [cut,score]

theorem count_card (b : ι → ℕ) :
    Restart.count y b x z = ((cut y x z b).card : ℝ) := by
  unfold cut Restart.count
  rw [card_biUnion, Nat.cast_sum]
  · refine sum_congr rfl ?_
    intro v hv
    rw [sum_boole,card_image_of_injective]
    exact fun a b e => (Prod.mk.inj e).2
  · intro u _ v _ huv
    rw [Function.onFun, disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,h⟩ := mem_image.mp hb
    exact huv (Prod.mk.inj h).1.symm

theorem cut_rank (hb : Independent K C b) :
    finrank K (span K (C '' (cut y x z b : Set (Key ι)))) = (cut y x z b).card := by
  have hi := (show LinearIndepOn K C {p | p.2 < b p.1} from hb).mono
    (t := (cut y x z b : Set (Key ι))) (fun p hp => ((in_cut y x z p).mp hp).1)
  rw [Set.image_eq_range,finrank_span_eq_card hi]
  exact Fintype.card_coe _

theorem count_dominates (hb : Scanned K C P b)
    (hs : ∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p)
    (hc : Independent K C c) :
    Restart.count y c x z ≤ Restart.count y b x z := by
  rw [count_card,count_card,← cut_rank y x z hc,← cut_rank y x z (independent hb)]
  apply Nat.cast_le.mpr
  letI := Module.Finite.span_of_finite K ((cut y x z b).finite_toSet.image C)
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  have hz := ((in_cut y x z p).mp hp).2
  apply span_mono _ (reduce_all hb p)
  exact Set.image_mono (fun u hu => (in_cut y x z u).mpr ⟨hu.1,hz.trans (hs u p hu.2)⟩)

end Counts

section Make
variable [Fintype ι]

/-- Actual priority exists for every positive mass, including repeated masses. -/
theorem make_priority {y : ι → ℝ} {x : ℝ} (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1) :
    ∃ P : Priority ι, ∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p := by
  classical
  let e := Fintype.equivFin ι
  let w := score y x
  let L (p q : Key ι) := w q < w p ∨ w q = w p ∧ e p.1 < e q.1
  have wl {p q} (h : L p q) : w q ≤ w p := h.elim le_of_lt (fun a => a.1.le)
  have lttrans {a b c} (h : L a b) (g : L b c) : L a c := by
    rcases h with h|h
    · exact Or.inl ((wl g).trans_lt h)
    rcases g with g|g
    · exact Or.inl (g.trans_eq h.1)
    · exact Or.inr ⟨g.1.trans h.1, h.2.trans g.2⟩
  have ls (u : ι) {a b : ℕ} (h : a < b) : L (u,a) (u,b) :=
    Or.inl (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hx hx1 h) (hy u))
  have tot (p q : Key ι) : L p q ∨ p = q ∨ L q p := by
    rcases lt_trichotomy (w q) (w p) with h|h|h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (e p.1) (e q.1) with he|he|he
      · exact Or.inl (Or.inr ⟨h,he⟩)
      · obtain ⟨u,a⟩ := p
        obtain ⟨v,b⟩ := q
        have huv : u = v := e.injective he
        subst v
        rcases lt_trichotomy a b with h'|h'|h'
        · exact Or.inl (ls u h')
        · subst b; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ls u h'))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,he⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  let S (p : Key ι) := {q | L q p}
  have sf (p : Key ι) : (S p).Finite := by
    have hp : 0 < w p := mul_pos (pow_pos hx _) (hy _)
    choose n hn using fun v => exists_pow_lt_of_lt_one (div_pos hp (hy v)) hx1
    apply (Set.finite_iUnion (fun v => (Set.finite_Iio (n v)).image (Prod.mk v))).subset
    rintro ⟨v,j⟩ hj
    apply Set.mem_iUnion.mpr
    refine ⟨v, j, ?_,rfl⟩
    change j < n v
    by_contra! ge
    have h := (pow_le_pow_of_le_one hx.le hx1.le ge).trans_lt (hn v)
    exact (not_lt_of_ge (wl hj)) ((lt_div_iff₀ (hy v)).mp h)
  let r (p : Key ι) := (S p).ncard
  have inc {p q} (h : L p q) : r p < r q := by
    apply Set.ncard_lt_ncard _ (sf q)
    refine ⟨fun _ hu => lttrans hu h, fun hn => ?_⟩
    have hf : L p p := hn h
    exact hf.elim (lt_irrefl _) (fun e => lt_irrefl _ e.2)
  have ri : Function.Injective r := by
    intro p q he
    rcases tot p q with h|h|h
    · exact ((inc h).ne he).elim
    · exact h
    · exact ((inc h).ne he.symm).elim
  have mov (p q) (h : r p < r q) (j : ℕ) : r (shift p j) < r (shift q j) := by
    have ws (a : Key ι) : w (shift a j) = x^j * w a := by
      simp only [w, score,shift,pow_add]
      ring
    apply inc
    rcases tot p q with l|l|l
    · unfold L
      rw [ws,ws]
      exact l.imp (fun he => mul_lt_mul_of_pos_left he (pow_pos hx j))
        (fun he => ⟨congrArg _ he.1,he.2⟩)
    · exact (h.ne (congrArg r l)).elim
    · exact (not_lt_of_ge (inc l).le h).elim
  refine ⟨⟨r, ri,fun v _ _ h => inc (ls v h),mov⟩,?_⟩
  intro p q h
  by_contra! hn
  exact (not_lt_of_ge h) (inc (show L q p from Or.inl hn))

theorem actual_scan {y : ι → ℝ} {x : ℝ} (hy : ∀ v, 0 < y v) (hx : 0 < x) (hx1 : x < 1)
    (A : E →ₗ[K] E) (hA : ∀ p, A (C p) = C (shift p 1)) (cap : Cap K C D) :
    ∃ (P : Priority ι) (b : ι → ℕ),
      b ≤ D ∧ Independent K C b ∧ Scanned K C P b ∧
      (∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p) ∧
      (∀ c, Independent K C c → ∀ z, Restart.count y c x z ≤ Restart.count y b x z) := by
  classical
  obtain ⟨P,hP⟩ := make_priority hy hx hx1
  obtain ⟨b,hD,hb⟩ := scan_exists P A hA cap
  exact ⟨P,b,hD,independent hb,hb,hP, fun _ hc z => count_dominates y x z hb hP hc⟩

end Make

section Concrete
open Polynomial
variable {m : ℕ} (s : Fin m → K) (B : Fin m → ι → ι → Prop)

structure Edge where
  i : Fin m
  u : ι
  v : ι
  h : B i u v

variable [DecidableEq ι]

def sign (w : ι) (e : Edge B) : K :=
  (if w = e.u then 1 else 0) - (if w = e.v then 1 else 0)

def column (a : Key ι) (e : Edge B) : K := s e.i^a.2 * sign B a.1 e

def diagonal : (Edge B → K) →ₗ[K] (Edge B → K) where
  toFun f e := s e.i * f e
  map_add' f g := by ext e; simp [mul_add]
  map_smul' a f := by ext e; simp [mul_left_comm]

theorem diagonal_step (a : Key ι) :
    diagonal s B (column s B a) = column s B (shift a 1) := by
  funext e
  simp [diagonal,column,shift,pow_succ',mul_assoc]

theorem relation (S : Finset (Fin m)) :
    ∃ c : ℕ → K, ∀ i ∈ S, (s i)^S.card = ∑ j ∈ range S.card, c j * s i ^ j := by
  let q (i : Fin m) := X - Polynomial.C (s i)
  let p := ∏ i ∈ S, q i
  have hm (t : Finset (Fin m)) : (∏ i ∈ t, q i).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd (t : Finset (Fin m)) : (∏ i ∈ t, q i).natDegree = t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi,natDegree_mul (monic_X_sub_C _).ne_zero (hm t).ne_zero,
        natDegree_X_sub_C,ih,card_insert_of_notMem hi,add_comm]
  refine ⟨fun j => -p.coeff j,?_⟩
  intro i hi
  have hz : p.eval (s i) = 0 := by
    unfold p
    rw [eval_prod]
    exact prod_eq_zero hi (by simp [q])
  have lead : p.coeff S.card = 1 := (hd S) ▸ (hm S).coeff_natDegree
  rw [eval_eq_sum_range,show p.natDegree = S.card from hd S,sum_range_succ,lead,one_mul] at hz
  simp only [neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)

/-- Only incidences at a given label are needed in its annihilator. -/
theorem column_cap (I : ι → Finset (Fin m))
    (h : ∀ i v w, B i v w → v ≠ w → i ∈ I v ∧ i ∈ I w) :
    Cap K (column s B) (fun v => (I v).card) := by
  intro v
  obtain ⟨c,hc⟩ := relation s (I v)
  have he : column s B (v,(I v).card) =
      ∑ j ∈ range (I v).card, c j • column s B (v,j) := by
    funext e
    simp only [sum_apply,Pi.smul_apply,column,smul_eq_mul,← mul_assoc,← sum_mul]
    by_cases hi : e.i ∈ I v
    · rw [hc _ hi]
    have hz : sign B v e = (0 : K) := by
      unfold sign
      by_cases he : e.u = e.v
      · rw [he,sub_self]
      obtain ⟨hu,hv⟩ := h _ _ _ e.h he
      have h1 : v ≠ e.u := fun hh => hi (hh.symm ▸ hu)
      have h2 : v ≠ e.v := fun hh => hi (hh.symm ▸ hv)
      simp [h1,h2]
    rw [hz,mul_zero,mul_zero]
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (subset_span ⟨(v,j),⟨rfl,mem_range.mp hj⟩,rfl⟩)

variable [Fintype ι]

theorem prefixFree (hi : Independent K (column s B) b) :
    Restart.PrefixFree s B b := by
  intro f he hd
  let g (a : Key ι) := (f a.1).coeff a.2
  let T : Finset (Key ι) := univ.biUnion (fun v => (range (b v)).image (Prod.mk v))
  have mem (p : Key ι) : p ∈ T ↔ p.2 < b p.1 := by
    rcases p with ⟨v,j⟩; simp [T]
  have rel : ∑ a ∈ T, g a • column s B a = 0 := by
    unfold T
    rw [sum_biUnion]
    · funext e
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      have ev (v : ι) :
          (∑ a ∈ (range (b v)).image (Prod.mk v), g a * column s B a e) =
          (f v).eval (s e.i) * sign B v e := by
        rw [sum_image (by intro i _ j _ hij; exact (Prod.mk.inj hij).2)]
        simp only [column,g,← mul_assoc,← sum_mul]
        by_cases hz : f v = 0
        · simp [hz]
        rw [eval_eq_sum_range' (hd v hz)]
      simp_rw [ev]
      simp [sign,mul_sub,sum_sub_distrib,he _ _ _ e.h]
    · intro u _ v _ huv
      rw [Function.onFun, disjoint_left]
      intro a ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,h⟩ := mem_image.mp hb
      exact huv (Prod.mk.inj h).1.symm
  have hz := (linearIndepOn_iff'.mp hi) T g (fun a ha => (mem a).mp ha) rel
  intro v
  by_contra hn
  exact (leadingCoeff_ne_zero.mpr hn) (hz (v,(f v).natDegree) ((mem _).mpr (hd v hn)))

end Concrete

section Matrices
variable {m : ℕ} [DecidableEq ι]
  (s : Fin m → K) (B : Fin m → ι → ι → Prop)
  (b : ι → ℕ) (T : ι → Finset (Key ι)) (c : ι → Key ι → K)

def evalCol (i : Fin m) (v : ι) : ι → K :=
  s i^b v • (Pi.single v (1:K) : ι → K) -
    ∑ a ∈ T v, (c v a * s i^a.2) • (Pi.single a.1 (1:K) : ι → K)

theorem respects
    (h : ∀ v, (∑ a ∈ T v, c v a • column s B a) = column s B (v,b v)) :
    ∀ i v u w, B i u w → evalCol s b T c i v u = evalCol s b T c i v w := by
  intro i v u w hB
  have e := congrFun (h v) (⟨i,u,w,hB⟩ : Edge B)
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,column,sign,← mul_assoc,mul_sub,sum_sub_distrib] at e
  simp only [evalCol,Pi.sub_apply,Pi.smul_apply,Pi.single_apply,sum_apply,smul_eq_mul]
  simp_rw [show ∀ j, u = j ↔ j = u from fun _ => eq_comm, show ∀ j, w = j ↔ j = w from fun _ => eq_comm]
  have exchange (a b c d : K) (h : a-b=c-d) : a-c=b-d := by
    calc
      a-c = (a-b)+(b-c) := by ring
      _ = b-d := by rw [h]; ring
  exact exchange _ _ _ _ e.symm

theorem presentation (P : Priority ι)
    (hlt : ∀ v, ∀ a ∈ T v, ∀ j, P.r (shift a j) < P.r (shift (v,b v) j))
    (R : Fin m → (J : Finset ι) → (J → K) →ₗ[K] (J → K))
    (hR : ∀ i (J : Finset ι) (v : J), (fun u : J => evalCol s b T c i v u) ∈
      LinearMap.range (R i J)) :
    Presentation s b (fun i J => finrank K (LinearMap.ker (R i J))) := by
  classical
  intro J
  let f (a : J × ℕ) : Key ι := (a.1.val,a.2)
  have hf : Function.Injective f := by
    rintro ⟨v,j⟩ ⟨w,k⟩ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine ⟨fun i => R i J,fun v j => P.r (v,j),
    fun v => (T v).preimage f hf.injOn, fun v a => c v (f a),fun i => rfl,?_,?_⟩
  · intro v a ha j
    exact hlt v (f a) (mem_preimage.mp ha) j
  intro i v
  refine Eq.mp (congrArg (fun g => g ∈ LinearMap.range (R i J)) ?_) (hR i J v)
  funext u
  let g (a : Key ι) := (c v a * s i^a.2) * ((Pi.single a.1 (1:K) : ι → K) u)
  have hz (a) (_ : a ∈ T v) (ho : a ∉ Set.range f) : g a = 0 := by
    have hn : u.val ≠ a.1 := fun h => ho ⟨(u,a.2),Prod.ext h rfl⟩
    simp [g,Pi.single_apply,hn]
  have hsum := Finset.sum_preimage f (T v) hf.injOn g hz
  simp only [evalCol,Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
  change _ - (∑ a ∈ T v, g a) = _
  rw [← hsum]
  simp [g,f,Pi.single_apply,Subtype.ext_iff]

end Matrices

section Sorting
variable [Fintype ι]
theorem sorted (b : ι → ℕ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (b ∘ e) := by
  let idx := Fintype.equivFin ι
  let key (v : ι) := b v * Fintype.card ι + (idx v).val
  have strict {v w} (h : b v < b w) : key v < key w := by
    have aux := Nat.mul_le_mul_right (Fintype.card ι) h
    rw [Nat.succ_mul] at aux
    unfold key
    have := (idx v).isLt
    omega
  have inj : Function.Injective key := by
    intro v w he
    rcases lt_trichotomy (b v) (b w) with h|h|h
    · exact ((strict h).ne he).elim
    · unfold key at he
      rw [h] at he
      exact idx.injective (Fin.ext (Nat.add_left_cancel he))
    · exact ((strict h).ne he.symm).elim
  letI : LinearOrder ι := LinearOrder.lift' key inj
  let g := (univ : Finset ι).orderIsoOfFin card_univ
  let e : Fin (Fintype.card ι) ≃ ι :=
    ⟨fun j => (g j).val,fun v => g.symm ⟨v,mem_univ v⟩,
      fun j => g.symm_apply_apply j, fun v => congrArg Subtype.val (g.apply_symm_apply ⟨v,mem_univ v⟩)⟩
  refine ⟨e,?_⟩
  intro i j hij
  have h : key (e i) ≤ key (e j) := g.monotone hij
  exact le_of_not_gt fun h' => (not_lt_of_ge h) (strict h')
end Sorting

section Result
open Polynomial
variable {m k : ℕ} {a : ℝ} [Fintype ι] [DecidableEq ι]

theorem strict_from_budget
    (s : Fin m → K) (B : Fin m → ι → ι → Prop) (I : ι → Finset (Fin m))
    (cover : ∀ i v w, B i v w → v ≠ w → i ∈ I v ∧ i ∈ I w)
    (f : ι → K[X]) (hd : ∀ v, (f v).natDegree ≤ k-1)
    (hB : ∀ i v w, B i v w → (f v).eval (s i) = (f w).eval (s i))
    (hi : Function.Injective f) (hk : 2 ≤ k) (hN : 2 ≤ Fintype.card ι)
    (ha : 0 < a) (ha1 : a < 1)
    (budget : ∀ x : ℝ, 0 < x → x < 1 → ∀ y : ι → ℝ, (∀ v,0 < y v) →
       ∀ (P : Priority ι) (b : ι → ℕ), Scanned K (column s B) P b →
       (∀ p q, P.r p ≤ P.r q → score y x q ≤ score y x p) →
       RowBudget m (fun v => (I v).card) b (x^k) (fun v => x^b v * y v)) :
    (∑ j : Fin (Fintype.card ι), (a^(k-1))^j.val) <
    ∑ v, ((1+a^k)/2)^(((I v).card : ℝ)/(k:ℝ)) := by
  classical
  let D := fun v => (I v).card
  let L := (Fintype.piFinset (fun v => range (D v + 1))).filter (Independent K (column s B))
  have mem (b) : b ∈ L ↔ b ≤ D ∧ Independent K (column s B) b := by
    simp only [L,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
    rfl
  have cap := column_cap s B I cover
  obtain ⟨_,b0,hle,hind,_⟩ := actual_scan (fun _ : ι => zero_lt_one)
    ha ha1 (diagonal s B) (diagonal_step s B) cap
  refine Restart.strict_ladder (C:=L) (D:=D) (m:=m) hk hN ha ha1 ⟨b0,(mem _).mpr ⟨hle,hind⟩⟩ ?_ ?_ ?_
  · intro v
    simpa using card_le_univ (I v)
  · intro b hb
    obtain ⟨e,he⟩ := sorted b
    have free := prefixFree s B ((mem b).mp hb).2
    exact ⟨e,Restart.ordered b e he (Restart.escape_of_messages free f hd hB hi)⟩
  · intro x hx hx1
    have hx0 := ha.trans hx
    let y := Restart.mass k D a x
    have hy (v) : 0 < y v := by unfold y Restart.mass; positivity
    obtain ⟨P,b,hle,hind,hb,hs,hcount⟩ := actual_scan hy hx0 hx1
      (diagonal s B) (diagonal_step s B) cap
    exact ⟨b,(mem _).mpr ⟨hle,hind⟩,
      fun c hc z _ => hcount c ((mem c).mp hc).2 z, budget x hx0 hx1 y hy P b hb hs⟩

end Result
end F6.Scan
