import Jets
import Cancel


/-!
Near saturation (at most one unit of total deficit) suffices for all double
indices to vanish in the third piece. The extra translation relation is
proved from commuting operators on the same module.
-/
noncomputable section
namespace Eight25
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

namespace System
variable (T : System K M)

/-- Only the cost of a full-rank simultaneous replacement is needed. An
    entering square costs one, and a cubic with a repeated index costs at
    most two, even if its third index is also equal to the other two. -/
def JointBudget {I J : Type} [Fintype I] [Fintype J]
    (b : Module.Basis I K (Piece T.J₁ T.Y))
    (c : Module.Basis J K (Piece T.J₂ T.H)) (rest need : ℕ) : Prop :=
  rest + 2 * Fintype.card I + 3 * Fintype.card J ≤ need + 1 ∧
    ∀ i k a d,
      Submodule.span K (insert (T.v i i) (b '' {x | x ≠ a})) = ⊤ →
      Submodule.span K (insert (T.w k i i) (c '' {y | y ≠ d})) = ⊤ →
      need ≤ rest + 2 * (Fintype.card I - 1) + 1 + 3 * (Fintype.card J - 1) + 2

theorem step₁ (k : Fin 8) (x : M) (h : x ∈ T.J₁) : T.δ k x ∈ T.J₂ := by
  refine T.raise_span (S := insert T.P (Set.range T.X)) k ?_ ?_ x h
  · exact fun _ a => Submodule.subset_span (Or.inl a)
  · rintro _ (rfl | ⟨j,rfl⟩)
    · exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨k,rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨(k,j),rfl⟩)

theorem square_to_cubic (i k : Fin 8) (h : T.v i i = 0) : T.w k i i = 0 := by
  have hi : T.Y (i,i) ∈ T.J₁ :=
    (Submodule.Quotient.mk_eq_zero T.J₁).mp (congrArg Subtype.val h)
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero T.J₂).mpr (T.step₁ k _ hi)

theorem repeat_zero {I J : Type} [Fintype I] [Fintype J]
    (b : Module.Basis I K (Piece T.J₁ T.Y)) (c : Module.Basis J K (Piece T.J₂ T.H))
    {rest need : ℕ} (bud : T.JointBudget b c rest need) (i k : Fin 8) :
    T.w k i i = 0 := by
  by_contra h
  have hv : T.v i i ≠ 0 := mt (T.square_to_cubic i k) h
  obtain ⟨a,ha⟩ := exchange b _ hv
  obtain ⟨d,hd⟩ := exchange c _ h
  have hi := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  have hj := Fintype.card_pos_iff.mpr (Nonempty.intro d)
  have l := bud.1
  have r := bud.2 i k a d ha hd
  omega

/-- The ninth diagonal is available even with one unit of deficit. -/
theorem translation_pair (τ : M →+ M) (comm : ∀ i x, τ (T.δ i x) = T.δ i (τ x))
    (trans : τ T.P = - ∑ i, T.δ i T.P) (aff : τ (τ T.P) = 0) :
    ∑ i, ∑ j, T.δ i (T.δ j T.P) = 0 := by
  rw [trans,map_neg,map_sum] at aff
  simp only [comm,trans,map_neg,map_sum,Finset.sum_neg_distrib,neg_neg] at aff
  exact aff

theorem translation_triple (τ : M →+ M) (comm : ∀ i x, τ (T.δ i x) = T.δ i (τ x))
    (trans : τ T.P = - ∑ i, T.δ i T.P) (aff : τ (τ T.P) = 0) (k : Fin 8) :
    ∑ i, ∑ j, T.w k i j = 0 := by
  have e := T.translation_pair τ comm trans aff
  have h := congrArg (fun x => T.J₂.mkQ (T.δ k x)) e
  apply (Piece T.J₂ T.H).subtype_injective
  simpa only [map_sum,map_zero,Submodule.subtype_apply,w,entry,H,Y,X] using h

#print axioms repeat_zero
#print axioms translation_pair
#print axioms translation_triple
end System
end Eight25
end



/-!
A genuine filtered-system test. Eight copies of one shift have a surviving
third derivative, despite the six-label spanning and prefix conditions.
This checks the importance of exchange/saturation. This system represents
no claimed projection collision.
-/
namespace Eight25.Controls

abbrev Space := ℚ × ℚ × ℚ × ℚ

def shift : Space →+ Space where
  toFun x := (0,x.1,x.2.1,x.2.2.1)
  map_zero' := rfl
  map_add' x y := by simp

def line : System ℚ Space where
  P := (1,0,0,0)
  δ := fun _ => shift
  d := fun _ _ => 0
  leib := by
    intro _ a x
    simp [shift]
  commute := fun _ _ _ => rfl

theorem six : line.First := by
  intro s hs j
  have pos : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t,ht⟩ := pos
  refine ⟨fun k => if k = (⟨t,ht⟩ : s) then 1 else 0, ?_⟩
  have same (a : Fin 8) : line.X a = line.X j := rfl
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [same t,sub_self]
  exact line.J₀.zero_mem

theorem pref (i : Fin 8) : line.Selected i := by
  refine ⟨{i}, by simp, fun j => ⟨fun _ => 1,?_⟩⟩
  have same (a : Fin 8) : line.Y (i,a) = line.Y (i,j) := rfl
  simp only [same, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_singleton, one_smul, sub_self]
  exact line.J₁.zero_mem

def fourth : Space →ₗ[ℚ] ℚ where
  toFun x := x.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem survives (i j k : Fin 8) : line.δ k (line.δ i (line.δ j line.P)) ∉ line.J₂ := by
  have h : line.J₂ ≤ LinearMap.ker fourth := by
    unfold System.J₂
    rw [Submodule.span_le]
    rintro _ ((rfl | ⟨t,rfl⟩) | ⟨p,rfl⟩) <;> exact LinearMap.mem_ker.mpr rfl
  intro he
  have nz : (1 : ℚ) = 0 := LinearMap.mem_ker.mp (h he)
  exact one_ne_zero nz

theorem no_budget {I : Type} [Fintype I]
    (b : Module.Basis I ℚ (Piece line.J₁ line.Y))
    (edges : ∀ a, ∃ p q, p ≠ q ∧ b a = line.v p q) {rest need : ℕ} :
    ¬ Budget b line.v rest need := by
  intro bud
  exact survives 0 1 2 (line.derivative_obstruction six b edges bud 0 1 2 (pref _) (pref _) (pref _))

#print axioms six
#print axioms pref
#print axioms survives
#print axioms no_budget
end Eight25.Controls


/-!
A concrete reduction of the main rank-test family. The rows of an actual
radix list are verified here to be pairwise independent. The remaining rank
tests involve only connected, simple matchings with row zero normalized.
-/
noncomputable section
namespace Eight25
open Eight24

def Distinct (D : Forms) :=
  ∀ i j, i ≠ j → ∀ x y, D i x = D i y → D j x = D j y → x = y

def slope (a b : ℕ) (i : Fin 8) : ℝ :=
  if i.val = 0 then 0 else if i.val = 2 then 1
  else 2 ^ (a * b ^ (i.val - 3) : ℕ)

def rows (a b : ℕ) : Forms := fun i =>
  if i.val = 1 then evalRow 0 1 else evalRow 1 (slope a b i)

def fixed25 := rows 43 25

theorem old_rows : fixed = rows 41 24 := by
  funext i
  unfold fixed rows slope
  split_ifs <;> first | rfl | omega

theorem finite_row {t u : ℝ} (e : t ≠ u) (x y : Plane)
    (h : evalRow 1 t x = evalRow 1 t y) (g : evalRow 1 u x = evalRow 1 u y) : x = y := by
  change 1 * x.1 + t * x.2 = 1 * y.1 + t * y.2 at h
  change 1 * x.1 + u * x.2 = 1 * y.1 + u * y.2 at g
  have cross : (t-u) * (x.2-y.2) = 0 := by
    calc
      _ = ((1 * x.1 + t * x.2) - (1 * y.1 + t * y.2)) -
        ((1 * x.1 + u * x.2) - (1 * y.1 + u * y.2)) := by ring
      _ = 0 := by rw [h,g,sub_self,sub_self,sub_self]
  have p := sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left (sub_ne_zero.mpr e))
  rw [p, one_mul, one_mul] at h
  exact Prod.ext (add_right_cancel h) p

theorem vertical_row {t : ℝ} (x y : Plane)
    (h : evalRow 0 1 x = evalRow 0 1 y) (g : evalRow 1 t x = evalRow 1 t y) : x = y := by
  change 0 * x.1 + 1 * x.2 = 0 * y.1 + 1 * y.2 at h
  change 1 * x.1 + t * x.2 = 1 * y.1 + t * y.2 at g
  simp only [zero_mul,one_mul,zero_add] at h
  rw [h, one_mul, one_mul] at g
  exact Prod.ext (add_right_cancel g) h

theorem slopes_strict {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    {i j : Fin 8} (hi : i.val ≠ 1) (hj : j.val ≠ 1) (lt : i.val < j.val) :
    slope a b i < slope a b j := by
  have h (k : Fin 8) : (1 : ℝ) < 2 ^ (a * b ^ (k.val - 3) : ℕ) :=
    one_lt_pow₀ one_lt_two (Nat.mul_pos ha (Nat.pow_pos (by omega))).ne'
  unfold slope
  split_ifs <;> first | omega | exact zero_lt_one | exact zero_lt_one.trans (h j) | exact h j |
    exact pow_lt_pow_right₀ one_lt_two (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb (by omega)) ha)

theorem rows_distinct {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : Distinct (rows a b) := by
  intro i j ne x y
  unfold rows
  split_ifs with hi hj
  · omega
  · exact vertical_row x y
  · exact fun p q => vertical_row x y q p
  · exact finite_row (by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val by omega) with h | h
      · exact (slopes_strict ha hb (i:=i) (j:=j) (by omega) (by omega) h).ne
      · exact (slopes_strict ha hb (i:=j) (j:=i) (by omega) (by omega) h).ne') x y

theorem rank_seven (D : Forms) (ind : Distinct D) : RankTest D 7 := by
  apply (rank_iff_no_cancelled D 7).mpr
  rintro ⟨X,Y,small,h⟩
  have large := cancelled_mass_lower D ind h
  omega

theorem fixed_seven : RankTest fixed 7 := by
  rw [old_rows]
  exact rank_seven _ (rows_distinct (by decide) (by decide))

theorem new_seven : RankTest fixed25 7 :=
  rank_seven (rows 43 25) (rows_distinct (by decide) (by decide))

def Core {n : ℕ} (ρ : Match n) : Prop :=
  (∀ j, ρ 0 j = j) ∧ (∀ j, Function.Injective (fun i => ρ i j)) ∧
  ∀ s : Finset (Fin n), s.Nonempty →
    (∀ i, s.map (ρ i).toEmbedding = s) → s = Finset.univ

def ReducedTest (D : Forms) (N : ℕ) : Prop :=
  ∀ n, 8 ≤ n → n ≤ N → ∀ ρ : Match n, Core ρ →
    ∃ j k : Fin n, ∀ p ∈ LinearMap.ker (obs D ρ), p.1 j = p.2 k

theorem subcollision {n : ℕ} (D : Forms) (x y : Fin n → Plane) (ρ : Match n)
    (diff : ∀ j k, x j ≠ y k) (laws : ∀ i j, D i (x j) = D i (y (ρ i j)))
    (s : Finset (Fin n)) (pos : s.Nonempty) (inv : ∀ i, s.map (ρ i).toEmbedding = s) :
    CancelledCollision D (s.val.map x) (s.val.map y) := by
  unfold CancelledCollision
  refine ⟨?_,?_,?_,?_⟩
  · rw [Multiset.card_map]
    exact Finset.card_pos.mpr pos
  · rw [Multiset.card_map,Multiset.card_map]
  · apply Multiset.disjoint_left.mpr
    intro r hr ht
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨k,_,e⟩ := Multiset.mem_map.mp ht
    exact diff j k e.symm
  · intro i
    rw [Multiset.map_map, Multiset.map_map]
    have e : D i ∘ x = (D i ∘ y) ∘ (ρ i).toEmbedding := funext (laws i)
    rw [e, ← Multiset.map_map, ← Finset.map_val, inv]

/-- A failed rank test has a genuine disjoint witness on a reduced tuple. -/
theorem witness (D : Forms) (ind : Distinct D) (N : ℕ) (bad : ¬ RankTest D N) :
    ∃ n, 8 ≤ n ∧ n ≤ N ∧ ∃ ρ : Match n, Core ρ ∧
      ∃ p ∈ LinearMap.ker (obs D ρ), ∀ j k, p.1 j ≠ p.2 k := by
  classical
  rw [rank_iff_no_cancelled, NoCancelled, not_not] at bad
  obtain ⟨A,B,size,h⟩ := bad
  let P := fun n : ℕ => ∃ X Y, Multiset.card X = n ∧ CancelledCollision D X Y
  have ex : ∃ n, P n := ⟨A.card,A,B,rfl,h⟩
  obtain ⟨X,Y,e,c⟩ := Nat.find_spec ex
  have small : X.card ≤ N := e.le.trans ((Nat.find_min' ex
    (show P A.card from ⟨A,B,rfl,h⟩)).trans size)
  have large := cancelled_mass_lower D ind c
  obtain ⟨x,y,σ,hx,hy,hp⟩ := lift_matching D X.card X Y rfl c.2.1.symm c.2.2.2
  let z := fun j => y (σ 0 j)
  let ρ : Match X.card := fun i => (σ i).trans (σ 0).symm
  have laws (i j) : D i (x j) = D i (z (ρ i j)) := by
    have l : D i (x j) = D i (y (σ i j)) :=
      sub_eq_zero.mp (congrFun (congrFun (LinearMap.mem_ker.mp hp) i) j)
    simpa only [ρ,z,Equiv.trans_apply,Equiv.apply_symm_apply] using l
  have diff (j k) : x j ≠ z k := by
    intro he
    have dis := c.2.2.1
    rw [← hx, ← hy] at dis
    exact Multiset.disjoint_left.mp dis (mem_bag_label x j)
      (he.symm ▸ mem_bag_label y (σ 0 k))
  refine ⟨X.card,large,small,ρ,⟨?_,?_,?_⟩,(x,z),?_,diff⟩
  · intro j
    exact (σ 0).symm_apply_apply j
  · intro k i j he
    by_contra ne
    apply diff k (ρ i k)
    apply ind i j ne _ _ (laws i k)
    rw [show ρ i k = ρ j k from he]
    exact laws j k
  · intro s pos inv
    have sub := subcollision D x z ρ diff laws s pos inv
    have bound := Nat.find_min' ex (show P s.card from
      ⟨s.val.map x,s.val.map z,Multiset.card_map x s.val,sub⟩)
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (le_of_eq e) bound
  · apply LinearMap.mem_ker.mpr
    funext i j
    exact sub_eq_zero.mpr (laws i j)

theorem rank_iff_reduced (D : Forms) (ind : Distinct D) (N : ℕ) :
    RankTest D N ↔ ReducedTest D N := by
  constructor
  · intro r n lo hi ρ _
    exact (rank_iff_forced_pair D N).mp r n (by omega) hi ρ
  · intro h
    by_contra bad
    obtain ⟨n,lo,hi,ρ,core,p,hp,diff⟩ := witness D ind N bad
    obtain ⟨j,k,force⟩ := h n lo hi ρ core
    exact diff j k (force p hp)

theorem old_reduced : RankTest fixed 24 ↔ ReducedTest fixed 24 := by
  rw [old_rows]
  exact rank_iff_reduced _ (rows_distinct (by decide) (by decide)) _

theorem new_reduced : RankTest fixed25 25 ↔ ReducedTest fixed25 25 :=
  rank_iff_reduced (rows 43 25) (rows_distinct (by decide) (by decide)) _

#print axioms rows_distinct
#print axioms fixed_seven
#print axioms new_seven
#print axioms witness
#print axioms old_reduced
#print axioms new_reduced
end Eight25
end

