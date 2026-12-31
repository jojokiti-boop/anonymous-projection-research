import Finish
import Mathlib.Tactic.Choose

/-! A literal witness for the list interface of F6.Transfer.Certified.
A child is indexed by the current leading polynomial, even when multiple
children happen to have identical row and leaf lists. At the root the
leaves are exactly the requested incidence sets, with multiplicity. -/
noncomputable section
namespace F6.Geo
open Finset Polynomial
open F6.Transfer
open scoped Classical
set_option maxHeartbeats 900000

variable {K : Type} [Field K] [Algebra ℝ K] {m k : ℕ} {s : Fin m → K}

/-- Forget the upper bound on a row index, retaining all its multiplicity data. -/
def rowList (I : Finset (Fin m)) : Rows := I.toList.map Fin.val

theorem rowList_nodup (I : Finset (Fin m)) : (rowList I).Nodup :=
  I.nodup_toList.map Fin.val_injective

@[simp] theorem rowList_length (I : Finset (Fin m)) : (rowList I).length = I.card := by
  simp [rowList]

theorem rowList_mem {i : Fin m} {I : Finset (Fin m)} (hi : i ∈ I) :
    i.val ∈ rowList I :=
  List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩

/-- Rebuild the actual profile on the numerical positions of the child list.
The polynomial at a position is extracted from the list before applying
the possibly noninjective function making a Child. -/
theorem indexed_profile (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    {U : Finset K[X]} (hu : 1 < U.card) (hd : ∀ p ∈ U, p.natDegree ≤ k-1)
    (c : K[X] → Child) (hc : ∀ p ∈ U, (c p).rows.length = (active (mom s) U p).card) :
    Profile m k (fun j : Fin (U.toList.map c).length =>
      ((U.toList.map c).get j).rows.length) := by
  let n := (U.toList.map c).length
  have he : n = U.toList.length := List.length_map c
  let f (j : Fin n) : K[X] := U.toList.get (Fin.cast he j)
  have hf (j : Fin n) : f j ∈ U := mem_toList.mp (List.get_mem _ _)
  have hinj : Function.Injective f := by
    intro i j h
    exact Fin.cast_injective he ((U.nodup_toList.get_inj_iff).mp h)
  have onto (p : K[X]) (hp : p ∈ U) : ∃ j : Fin n, f j = p := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_toList.mpr hp)
    exact ⟨Fin.cast he.symm i,by simpa [f] using hi⟩
  let B (i : Fin m) (j l : Fin n) := mom s i (f j) = mom s i (f l)
  let I (j : Fin n) := active (mom s) U (f j)
  have cover (i : Fin m) (j l : Fin n) (h : B i j l) (hne : j ≠ l) :
      i ∈ I j ∧ i ∈ I l := by
    have hn := hinj.ne hne
    exact ⟨(active_iff _ _ _ _).mpr ⟨f l,hf l,hn.symm,h⟩,
      (active_iff _ _ _ _).mpr ⟨f j,hf j,hn,Eq.symm h⟩⟩
  have mate (i : Fin m) (j : Fin n) (h : i ∈ I j) : ∃ x y, B i j x ∧ B i j y ∧ x ≠ y := by
    obtain ⟨p,hp,hn,hp'⟩ := (active_iff _ _ _ _).mp h
    obtain ⟨l,rfl⟩ := onto p hp
    exact ⟨l,j,hp',rfl,fun e => hn (congrArg f e)⟩
  have hN : 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,he,length_toList]
    exact hu
  have hd' (j : Fin n) := hd (f j) (hf j)
  have hB (i : Fin m) (j l : Fin n) (h : B i j l) :
      (f j).eval (s i) = (f l).eval (s i) := h
  have hpos (j : Fin n) : (U.toList.map c).get j = c (f j) := by
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  have hlength : (fun j : Fin (U.toList.map c).length =>
      ((U.toList.map c).get j).rows.length) = (fun j : Fin n => (I j).card) := by
    funext j
    rw [hpos]
    exact hc _ (hf j)
  rw [hlength]
  exact Scan.profile_from_budget s B I cover f hd' hB hinj hk hN
    (actual_budget hal B I mate f hd' hB hinj hk)

omit [Algebra ℝ K] in
/-- Every label occurs exactly once after concatenating the fiber enumerations.
This is proved on the labels before mapping them to possibly repeated leaves. -/
theorem flatten_fibers (S : Finset (Label K k)) (r : ℕ)
    (L : K[X] → List (Label K k))
    (hl : ∀ p ∈ S.image (headPoly r), (L p).Perm (fiber S r p).toList) :
    ((S.image (headPoly r)).toList.flatMap L).Perm S.toList := by
  let U := S.image (headPoly r)
  have hm {p : K[X]} (hp : p ∈ U.toList) (x : Label K k) :
      x ∈ L p ↔ x ∈ S ∧ headPoly r x = p := by
    rw [(hl p (mem_toList.mp hp)).mem_iff,mem_toList]
    exact mem_filter
  have nd : (U.toList.flatMap L).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p hp =>
      (hl p (mem_toList.mp hp)).symm.nodup (nodup_toList _),?_⟩
    refine U.nodup_toList.imp_of_mem ?_
    intro p q hp hq hn x hx hy
    exact hn (((hm hp x).mp hx).2.symm.trans ((hm hq x).mp hy).2)
  refine (List.perm_ext_iff_of_nodup nd S.nodup_toList).mpr ?_
  intro x
  rw [List.mem_flatMap,mem_toList]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ((hm hp x).mp hx).1
  · intro hx
    have hp : headPoly r x ∈ U.toList := mem_toList.mpr (mem_image_of_mem _ hx)
    exact ⟨_,hp,(hm hp x).mpr ⟨hx,rfl⟩⟩

/-- Inductive invariant. Any requested incidence not yet charged must have
a distinct partner among the current labels. The incoming path may repeat rows. -/
theorem certify_subtree (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (z : Fin m → Fin k → K) (I : Label K k → Finset (Fin m))
    (S : Finset (Label K k)) (P : Rows) (hS : 0 < S.card)
    (hc : ∀ x ∈ S, ∀ i ∈ I x, i.val ∈ P ∨ i ∈ active (obs s z) S x) :
    ∃ L : List (Label K k), L.Perm S.toList ∧
      Certified m k P (L.map (fun x => rowList (I x))) (decide (1 < S.card)) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases h : 1 < S.card
    · obtain ⟨r,hr⟩ := first_exists h
      let U := S.image (headPoly r)
      let pay (p : K[X]) := rowList (active (mom s) U p)
      have kids (p : K[X]) (hp : p ∈ U) :
          ∃ L : List (Label K k), L.Perm (fiber S r p).toList ∧
            Certified m k (P ++ pay p) (L.map (fun x => rowList (I x)))
              (decide (1 < (fiber S r p).card)) := by
        refine ih _ (fiber_small hr p) _ (fiber_pos hp) ?_
        intro x hx i hi
        rcases hc x (mem_filter.mp hx).1 i hi with prev | act
        · exact .inl (List.mem_append.mpr (.inl prev))
        rcases mem_union.mp (charge_subset s z hr hx act) with here | later
        · exact .inl (List.mem_append.mpr (.inr (rowList_mem here)))
        exact .inr later
      choose! L hp hcert using kids
      let c (p : K[X]) : Child := ⟨pay p,decide (1 < (fiber S r p).card),
        (L p).map (fun x => rowList (I x))⟩
      have hpfl := indexed_profile hal hk hr.1 head_family c
        (fun p _ => rowList_length _)
      have assembled := Certified.split (P:=P) (U.toList.map c) hpfl (by
        intro a ha
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
        exact hcert p (mem_toList.mp hp'))
      refine ⟨U.toList.flatMap L,flatten_fibers S r L hp,?_⟩
      rw [decide_eq_true h,List.map_flatMap]
      rw [List.flatMap_map] at assembled
      exact assembled
    · obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      refine ⟨[x],by simp,?_⟩
      rw [decide_eq_false h,List.map_singleton]
      refine Certified.leaf (rowList_nodup _) ?_
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      rcases hc x (mem_singleton_self _) i (mem_toList.mp hi) with prev | act
      · exact prev
      obtain ⟨y,hy,hn,_⟩ := (active_iff _ _ _ _).mp act
      exact False.elim (hn (mem_singleton.mp hy))

/-- The actual incidence lists at the root, up to a permutation of labels. -/
theorem certify (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (z : Fin m → Fin k → K) (S : Finset (Label K k)) (hS : 1 < S.card) :
    ∃ L : Leaves,
      L.Perm (S.toList.map (fun x => rowList (active (obs s z) S x))) ∧
      Certified m k [] L true := by
  obtain ⟨L,hl,cert⟩ := certify_subtree hal hk z (active (obs s z) S) S []
    (Nat.zero_lt_of_lt hS) (fun _ _ _ hi => .inr hi)
  rw [decide_eq_true hS] at cert
  exact ⟨_,hl.map _,cert⟩

/-- Reproves strict dyadic mass through the literal list certificate. -/
theorem certified_strict (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (z : Fin m → Fin k → K) (S : Finset (Label K k)) (hS : 1 < S.card) :
    1 < F6.Geo.mass (base k) (obs s z) S := by
  obtain ⟨L,hl,cert⟩ := certify hal hk z S hS
  have h := heterogeneous hk cert
  rw [(hl.map _).sum_eq,List.map_map,Finset.sum_map_toList] at h
  unfold F6.Geo.mass
  simp only [Function.comp_apply,rowList_length] at h
  simp_rw [base_pow]
  exact h

/-- An endpoint contradiction obtained by running the old tree consumer. -/
theorem certified_endpoint {n : ℕ} (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k)
    (z : Fin m → Fin k → K) (S : Finset (Label K k)) (hS : 1 < S.card)
    (hlen : S.card ≤ 2*n) (hbound : (2*n)^k ≤ 2^m)
    (all : ∀ x ∈ S, (active (obs s z) S x).card = m) : False := by
  obtain ⟨L,hl,cert⟩ := certify hal hk z S hS
  apply no_collision hk hbound _ _ cert
  · rw [hl.length_eq,List.length_map,length_toList]
    exact hlen
  · intro J hJ
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hl.mem_iff.mp hJ)
    rw [rowList_length]
    exact all x (mem_toList.mp hx)

end F6.Geo

noncomputable section
namespace F6.Geo
open Finset Polynomial
open F6.Transfer
open scoped Classical
set_option maxHeartbeats 1000000

variable {m k N : ℕ}

/-- A genuine certificate with precisely the original row sets, counting
repeated row sets once for each of their distinct labels. -/
def Tracking {α β : Type} (k : ℕ) (u : Fin m → α → β) (S : Finset α) : Prop :=
  ∃ L : Leaves, L.Perm (S.toList.map (fun x => rowList (active u S x))) ∧
    Certified m k [] L true

/-- Extra matches in a symbolic realization are harmless. We retain the
original, possibly smaller, incidence sets throughout the recursion. -/
theorem track_image {K α β : Type} [Field K] [Algebra ℝ K] {s : Fin m → K}
    (hal : AlgebraicIndependent ℝ s) (hk : 2 ≤ k) (z : Fin m → Fin k → K)
    (u : Fin m → α → β) (S : Finset α) (hS : 1 < S.card)
    (f : α → Label K k) (hf : Set.InjOn f ↑S)
    (he : ∀ i, ∀ x ∈ S, ∀ y ∈ S, u i x = u i y → obs s z i (f x) = obs s z i (f y)) :
    Tracking k u S := by
  letI : Nonempty α := (card_pos.mp (Nat.zero_lt_of_lt hS)).to_subtype.map Subtype.val
  let I (v : Label K k) := active u S (Function.invFunOn f ↑S v)
  have hid (x : α) (hx : x ∈ S) : I (f x) = active u S x := by
    unfold I
    rw [hf.leftInvOn_invFunOn hx]
  have hcard : 1 < (S.image f).card := by rw [card_image_iff.mpr hf]; exact hS
  have hcov (v : Label K k) (hv : v ∈ S.image f) (i : Fin m) (hi : i ∈ I v) :
      i.val ∈ ([] : Rows) ∨ i ∈ active (obs s z) (S.image f) v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [hid x hx] at hi
    obtain ⟨y,hy,hn,eq⟩ := (active_iff _ _ _ _).mp hi
    exact .inr ((active_iff _ _ _ _).mpr
      ⟨_,mem_image_of_mem f hy,fun h => hn (hf hy hx h),he i x hx y hy eq⟩)
  obtain ⟨L,hl,cert⟩ := certify_subtree hal hk z I (S.image f) []
    (Nat.zero_lt_of_lt hcard) hcov
  rw [decide_eq_true hcard] at cert
  have hp : (S.image f).toList.Perm (S.toList.map f) := by
    have hn : (S.toList.map f).Nodup :=
      S.nodup_toList.map_on (fun _ ha _ hb => hf (mem_toList.mp ha) (mem_toList.mp hb))
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) hn).mpr
    intro v
    simp only [List.mem_map,mem_toList,mem_image]
  refine ⟨_,?_,cert⟩
  have h := (hl.trans hp).map (fun v => rowList (I v))
  rw [List.map_map] at h
  refine h.trans (List.Perm.of_eq (List.map_congr_left ?_))
  intro x hx
  exact congrArg rowList (hid x (mem_toList.mp hx))

/-- Clear one denominator for all coordinates of all labels, retaining
the indexing by the original finite type. -/
theorem clear_indexed {K L ι : Type} [Field K] [Field L]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Finite ι]
    {ρ : K →+* L} {u : Fin m → Fin k → K} {s : Fin m → K}
    {z : Fin m → Fin k → K} (he : Carries ρ u s z)
    (Y : ι → Fin k → K) (hy : Function.Injective Y) :
    ∃ Z : ι → Label K k, Function.Injective Z ∧
      ∀ i a b, proj u i (Y a) = proj u i (Y b) ↔ obs s z i (Z a) = obs s z i (Z b) := by
  let v (a : ι × Fin k) := ρ (Y a.1 a.2)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors K[X]) v
  let A := algebraMap K[X] L
  have hd0 : A d.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have numer (a : ι) (j : Fin k) : ∃ g : K[X], A g = A d.val * ρ (Y a j) := by
    obtain ⟨g,hg⟩ := hd (a,j)
    exact ⟨g,hg.trans (Algebra.smul_def _ _)⟩
  choose Z hz using numer
  have hin : Function.Injective Z := by
    intro a b e
    apply hy
    funext j
    apply ρ.injective
    apply mul_left_cancel₀ hd0
    rw [← hz a j, ← hz b j,e]
  have hobs (i : Fin m) (a : ι) :
      A (obs s z i (Z a)) = A d.val * ρ (proj u i (Y a)) := by
    unfold obs proj
    rw [map_sum,map_sum,mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [map_mul,hz a j,map_mul,he i j]
    change A _ * (A d.val * ρ (Y a j)) = A d.val * (A _ * ρ (Y a j))
    exact mul_left_comm _ _ _
  refine ⟨Z,hin,?_⟩
  intro i a b
  have ha : Function.Injective A := IsFractionRing.injective _ _
  rw [← ha.eq_iff, hobs i a, hobs i b, mul_right_inj' hd0, ρ.injective.eq_iff]

/-- One open set supports literal list certificates simultaneously for every
real set of between two and N labels. No moment inequality is assumed. -/
theorem real_certificates (m N : ℕ) (hk : 2 ≤ k) :
    ∃ d : Par m k, d ≠ 0 ∧
      (∀ A : Coord m k → Set ℝ, (∀ i, (A i).Infinite) →
        ∃ x ∈ Set.univ.pi A, MvPolynomial.eval x d ≠ 0) ∧
      (∀ x : Coord m k → ℝ, MvPolynomial.eval x d ≠ 0 →
        ∀ S : Finset (Fin k → ℝ), 1 < S.card → S.card ≤ N →
          Tracking k (proj (realRows x)) S) := by
  let K := FractionRing (Par m k)
  let v : Coord m k → K := coordinates K
  let j₀ (i : Fin m) : Coord m k := (i,⟨0,by omega⟩)
  let s := v ∘ j₀
  have hv : AlgebraicIndependent ℝ v := independent K
  have hs : AlgebraicIndependent ℝ s := hv.comp j₀ (fun _ _ e => congrArg Prod.fst e)
  let a (p : Coord m k) := (s p.1)^p.2.val
  let z (i : Fin m) (j : Fin k) := v (i,j) - a (i,j)
  obtain ⟨ρ,hρ⟩ := homotopy_embedding (K:=K) (L:=FractionRing K[X]) v a hv
  have he : Carries ρ (genericRow (m:=m) (k:=k) K) s z := fun i j => hρ (i,j)
  let u (i : Fin m) (j : Fin k) : Par m k := MvPolynomial.X (i,j)
  choose d hne _ hsp using (fun l : ℕ => generic_projections K (Fin l) u)
  let D := ∏ l ∈ range (N+1), d l
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun l _ => hne l)
  refine ⟨D,hD,?_,?_⟩
  · intro A hA
    by_contra! h
    exact hD (MvPolynomial.funext_set A hA (fun x hx => by rw [h x hx,map_zero]))
  intro x hx S hS hN
  have hdx : MvPolynomial.eval x (d S.card) ≠ 0 := by
    unfold D at hx
    rw [map_prod] at hx
    exact prod_ne_zero_iff.mp hx _ (mem_range.mpr (by omega))
  let e : ↥S ≃ Fin S.card := S.equivFin
  let y (t : Fin S.card) := (e.symm t).val
  have hy : Function.Injective y := Subtype.val_injective.comp e.symm.injective
  obtain ⟨Y,hY,hmatch⟩ := hsp S.card x hdx y hy
  obtain ⟨Z,hZ,hobs⟩ := clear_indexed he Y hY
  let f (b : Fin k → ℝ) : Label K k := if hb : b ∈ S then Z (e ⟨b,hb⟩) else 0
  have hf : Set.InjOn f ↑S := by
    intro b hb c hc h
    change b ∈ S at hb
    change c ∈ S at hc
    unfold f at h
    rw [dif_pos hb, dif_pos hc] at h
    exact congrArg Subtype.val (e.injective (hZ h))
  apply track_image hs hk z _ S hS f hf
  intro i b hb c hc eq
  unfold f
  rw [dif_pos hb, dif_pos hc, ← hobs]
  apply hmatch i
  simp only [u,MvPolynomial.eval_X,y,Equiv.symm_apply_apply]
  exact eq

/-- Complete old list-certificate route, including the exact integer boundary. -/
theorem separate_certified {n : ℕ} (hk : 2 ≤ k) (hbound : (2*n)^k ≤ 2^m) :
    Separates m k n := by
  obtain ⟨d,hd,grid,hcert⟩ := real_certificates m (2*n) hk
  refine ⟨d,hd,grid,?_⟩
  intro x hx
  apply separate (u:=proj (realRows x))
  intro S hS hN all
  obtain ⟨L,hl,cert⟩ := hcert x hx S hS hN
  apply no_collision hk hbound _ _ cert
  · rw [hl.length_eq,List.length_map,length_toList]
    exact hN
  · intro J hJ
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hl.mem_iff.mp hJ)
    have ha : active (proj (realRows x)) S b = univ := by
      ext i
      simp [active_iff,all b (mem_toList.mp hb) i]
    rw [rowList_length,ha,card_univ,Fintype.card_fin]

end F6.Geo
