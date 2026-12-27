import Strict

/-!
One positive integer frame, fixed in advance, works simultaneously for
all point sets of bounded size, and for signed atomic weights. The result
for weights even allows arbitrary abelian coefficient groups.
-/
namespace Erasure
noncomputable section
open Finset

variable {m n N d D : ℕ} {V : Type*}

abbrev Rows (m : ℕ) (V : Type*) := Fin m → V → ℝ

def crowded (u : Rows m V) (S : Finset V) (x : V) : Finset (Fin m) := by
  classical
  exact univ.filter (fun a => ∃ y ∈ S, x ≠ y ∧ u a x = u a y)

theorem crowded_iff (u : Rows m V) (S : Finset V) (x : V) (a : Fin m) :
    a ∈ crowded u S x ↔ ∃ y ∈ S, x ≠ y ∧ u a x = u a y := by simp [crowded]

def Isolates (u : Rows m V) (N D : ℕ) :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ N → ∃ x ∈ S, (crowded u S x).card < D

abbrev Choices (m N : ℕ) := Fin m → Fin N → Fin N

def arrowsAt (f : Choices m N) : Pattern m (Fin N) :=
  fun a i j => i ≠ j ∧ f a i = j

def boxWidth (m N d : ℕ) := Fintype.card (Choices m N × Fin m × Fin N × Fin N) * d + 1

def frame (t : Fin m → ℕ) : Rows m (Point d) := fun a => row (t a)

theorem size_test (s : Fin m → ℝ) (inj : Function.Injective s)
    (ok : ∀ f : Choices m N, Witness (arrowsAt f) s d → Mobile (arrowsAt f) s d)
    (S : Finset (Point d)) (non : S.Nonempty) (sz : S.card ≤ N)
    (pos : 0 < D) (many : ∀ x ∈ S, D ≤ (crowded (fun a => row (s a)) S x).card) : 2^D < N^(d+1) := by
  classical
  let u : Rows m (Point d) := fun a => row (s a)
  obtain ⟨w,mem,onto⟩ := enumerate S non sz
  have one (a i) : ∃ j, (a ∈ crowded u S (w i) → i ≠ j) ∧
      (i ≠ j → w i ≠ w j ∧ u a (w i) = u a (w j)) := by
    by_cases h : a ∈ crowded u S (w i)
    · obtain ⟨y,hy,neq,eq⟩ := (crowded_iff _ _ _ _).mp h
      obtain ⟨j,rfl⟩ := onto y hy
      exact ⟨j,fun _ e => neq (congrArg w e),fun _ => ⟨neq,eq⟩⟩
    exact ⟨i,by simp [h]⟩
  choose f hf using one
  have hit (i) : D ≤ incidence (arrowsAt f) i := by
    refine (many (w i) (mem i)).trans ?_
    unfold incidence
    refine le_trans (b := (univ.filter (fun a => i ∈ active (arrowsAt f) a)).card) ?_ ?_
    case refine_2 => rw [card_filter]; exact le_of_eq (sum_congr rfl (fun a _ => by by_cases h : i ∈ active (arrowsAt f) a <;> simp [h]))
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(active_iff _ _ _).mpr ⟨f a i,(hf a i).1 ha,rfl⟩⟩
  have wit : Witness (arrowsAt f) s d := by

    refine ⟨fun i => poly (w i),⟨fun _ => poly_degree _,?_⟩,?_⟩
    · rintro a _ i j ⟨ne,rfl⟩
      rw [poly_eval,poly_eval]
      exact ((hf a i).2 ne).2
    rintro a i j ⟨ne,rfl⟩
    exact poly_inj.ne ((hf a i).2 ne).1
  haveI : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (card_pos.mpr non) sz)⟩
  simpa using strict_partial (arrowsAt f) s inj (ok f wit) D pos hit wit

theorem isolating_frame (m N d : ℕ) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i ∧ t i ≤ m * boxWidth m N d) ∧
    ∀ D : ℕ, 0 < D → N^(d+1) ≤ 2^D → Isolates (frame (d := d) t) N D := by
  let L := boxWidth m N d
  let e := Fintype.equivFin (Fin m × Fin L)
  let w (p : Fin m × Fin L) := (e p).val + 1
  have ew : Function.Injective w :=
    fun _ _ eq => e.injective (Fin.ext (Nat.add_right_cancel eq))
  let v (p : Fin m × Fin L) := (w p : ℝ)
  have ev : Function.Injective v := fun _ _ eq => ew (Nat.cast_injective eq)
  obtain ⟨x,hx⟩ := choose_grid (arrowsAt (m := m) (N := N)) v ev
    (show _ * d < L from Nat.lt_succ_self _)
  let t := fun i => w (i,x i)
  have inj : Function.Injective t := fun _ _ g => (Prod.mk.inj (ew g)).1
  have gi : Function.Injective (nodes v x) := fun _ _ g => (Prod.mk.inj (ev g)).1
  refine ⟨t,inj,fun i => ⟨Nat.succ_pos _,?_⟩,?_⟩
  · have h := (e (i,x i)).isLt
    exact Nat.le_trans (show t i ≤ Fintype.card (Fin m × Fin L) from h)
      (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  intro D pos cut S non sz
  by_contra! no
  exact cut.not_gt (size_test _ gi hx S non sz pos no)

theorem graded_literal (m n d : ℕ) (posm : 0 < m) (cut : (2*n)^(d+1) ≤ 2^m) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i ∧ t i ≤ m * boxWidth m (2*n) d) ∧
      ∀ X Y : Multiset (Fin (d+1) → ℝ), X.card = n → Y.card = n →
      (∀ a, X.map (fun x => ∑ i, (t a:ℝ)^i.val * x i) =
            Y.map (fun x => ∑ i, (t a:ℝ)^i.val * x i)) → X = Y := by
  classical
  obtain ⟨t,inj,b,h⟩ := isolating_frame m (2*n) d
  refine ⟨t,inj,b,?_⟩
  intro X Y sx sy eq
  by_contra ne
  obtain ⟨w,hw⟩ := labels (frame t) X Y sx sy ne eq
  have pos : 0 < n := by
    by_contra! l
    exact ne ((Multiset.card_eq_zero.mp (by omega : X.card = 0)).trans
      (Multiset.card_eq_zero.mp (by omega : Y.card = 0)).symm)
  let S := univ.image w
  have non : S.Nonempty := ⟨w ⟨0,by omega⟩,mem_image_of_mem w (mem_univ _)⟩
  obtain ⟨x,hx,c⟩ := h m posm cut S non (card_image_le.trans (by simp))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have sub : univ ⊆ crowded (frame t) S (w i) := by
    intro a _
    obtain ⟨j,hj,eq⟩ := hw a i
    exact (crowded_iff _ _ _ _).mpr ⟨w j,mem_image_of_mem w (mem_univ _),hj,eq⟩
  exact c.not_ge (by simpa using card_le_card sub)


variable {G : Type*} [AddCommGroup G]

abbrev Bins (m : ℕ) (G : Type*) [Zero G] := Fin m → (ℝ →₀ G)

def scan (u : Rows m V) (P : V →₀ G) : Bins m G :=
  fun a => Finsupp.mapDomain (u a) P

@[simp] theorem scan_zero (u : Rows m V) : scan u (0 : V →₀ G) = 0 := by
  funext a
  exact Finsupp.mapDomain_zero

theorem scan_sub (u : Rows m V) (P Q : V →₀ G) : scan u (P-Q) = scan u P - scan u Q := by
  funext a
  exact map_sub (Finsupp.mapDomain.addMonoidHom (u a)) P Q

theorem scan_atom (u : Rows m V) (x : V) (w : G) (a : Fin m) :
    scan u (Finsupp.single x w) a = Finsupp.single (u a x) w :=
  Finsupp.mapDomain_single

theorem scan_isolated (u : Rows m V) (P : V →₀ G) (x : V) (hx : x ∈ P.support)
    (a : Fin m) (ha : a ∉ crowded u P.support x) :
    scan u P a (u a x) = P x := by
  change (P.sum (fun y w => Finsupp.single (u a y) w)) (u a x) = P x
  rw [Finsupp.sum_apply,Finsupp.sum,sum_eq_single_of_mem x hx]
  · exact Finsupp.single_eq_same
  intro y hy ne
  exact Finsupp.single_eq_of_ne (fun eq => ha ((crowded_iff _ _ _ _).mpr ⟨y,hy,ne.symm,eq⟩))

theorem unique_weight (u : Rows m V) (iso : Isolates u (2*n) D)
    (T : Finset (Fin m)) (many : D ≤ T.card) (P Q : V →₀ G)
    (p : P.support.card ≤ n) (q : Q.support.card ≤ n)
    (eq : ∀ a ∈ T, scan u P a = scan u Q a) : P = Q := by
  classical
  by_contra ne
  have sz : (P-Q).support.card ≤ 2*n :=
    (card_le_card Finsupp.support_sub).trans ((card_union_le _ _).trans (by omega))
  obtain ⟨x,hx,c⟩ := iso _ (Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr ne)) sz
  apply c.not_ge
  refine many.trans (card_le_card ?_)
  intro a ha
  by_contra no
  have s := scan_isolated u (P-Q) x hx a no
  rw [scan_sub,Pi.sub_apply,eq a ha,sub_self] at s
  exact Finsupp.mem_support_iff.mp hx s.symm

theorem weighted_literal (m n d D : ℕ) (posD : 0 < D) (cut : (2*n)^(d+1) ≤ 2^D) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧ (∀ i, 0 < t i ∧ t i ≤ m * boxWidth m (2*n) d) ∧
    ∀ (T : Finset (Fin m)), D ≤ T.card → ∀ P Q : (Fin (d+1) → ℝ) →₀ G,
      P.support.card ≤ n → Q.support.card ≤ n →
      (∀ a ∈ T,
        Finsupp.mapDomain (fun x => ∑ i, (t a:ℝ)^i.val * x i) P =
        Finsupp.mapDomain (fun x => ∑ i, (t a:ℝ)^i.val * x i) Q) → P = Q := by
  obtain ⟨t,inj,b,h⟩ := isolating_frame m (2*n) d
  exact ⟨t,inj,b,unique_weight (frame t) (h D posD cut)⟩

end
end Erasure

#print axioms Erasure.isolating_frame
#print axioms Erasure.graded_literal
#print axioms Erasure.weighted_literal

