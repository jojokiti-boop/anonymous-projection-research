import Conic21Target
import Mathlib.Tactic.Ring
open Module LinearMap Submodule Finset
open scoped Classical
noncomputable section
namespace F21

theorem tensorRankClaim : TensorRankClaim := by
  intro K I V W _ _ _ _ _ _ _ _ x y c hc hz
  let X : Dual K V →ₗ[K] (I → K) :=
    { toFun := fun f i => c i * f (x i)
      map_add' := by intro u v; funext i; simp [mul_add]
      map_smul' := by intro a v; funext i; simp [mul_left_comm] }
  let Y : (I → K) →ₗ[K] W :=
    { toFun := fun t => ∑ i, t i • y i
      map_add' := by intro u v; simp [add_smul,sum_add_distrib]
      map_smul' := by intro a v; simp [smul_sum,mul_smul] }
  have eq : ker X = (span K (Set.range x)).dualAnnihilator := by
    apply le_antisymm
    · intro f hf
      apply (mem_dualAnnihilator f).mpr
      suffices span K (Set.range x) ≤ ker f from fun _ h => mem_ker.mp (this h)
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply mem_ker.mpr
      exact (mul_eq_zero.mp (show c i * f (x i) = 0 from
        congrFun (mem_ker.mp hf) i)).resolve_left (hc i)
    intro f hf
    apply mem_ker.mpr
    funext i
    change c i * f (x i) = 0
    rw [(mem_dualAnnihilator f).mp hf _ (subset_span (Set.mem_range_self _)),mul_zero]
  have sy : span K (Set.range y) ≤ range Y := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    simp [Y,Pi.single_apply,ite_smul]
  have ann : range X ≤ ker Y := by
    rintro _ ⟨f,rfl⟩
    exact mem_ker.mpr (hz f)
  have a := X.finrank_range_add_finrank_ker
  rw [eq,Subspace.dual_finrank_eq] at a
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (span K (Set.range x))
  have d := Y.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  have e := Submodule.finrank_mono sy
  have f := Submodule.finrank_mono ann
  omega

variable {K I : Type} [Field K]
private abbrev CnV (K : Type) := Fin 4 → K

private def cnSpan (v : I → CnV K) (s : Finset I) := span K (v '' (s : Set I))

private theorem cnMono {v : I → CnV K} {s t : Finset I} (h : s ⊆ t) :
    cnSpan v s ≤ cnSpan v t := span_mono (Set.image_mono (coe_subset.mpr h))

private theorem cnIsolate {x y : I → K} (hx : Function.Injective x) (hy : Function.Injective y)
    (s : Finset I) (hs : #s ≤ 3) (i : I) (hi : i ∈ s) :
    ∃ f : Dual K (CnV K), f (segrePt (x i) (y i)) ≠ 0 ∧
      ∀ j ∈ s.erase i, f (segrePt (x j) (y j)) = 0 := by
  let e (a : Fin 4) : Dual K (CnV K) := LinearMap.proj a
  have le : #(s.erase i) ≤ 2 := by rw [card_erase_of_mem hi]; omega
  have other (j) (hj : j ∈ s.erase i) : x i - x j ≠ 0 ∧ y i - y j ≠ 0 := by
    have ne := (mem_erase.mp hj).1.symm
    exact ⟨sub_ne_zero.mpr (fun l => ne (hx l)),sub_ne_zero.mpr (fun l => ne (hy l))⟩
  rcases (show #(s.erase i) = 0 ∨ #(s.erase i) = 1 ∨ #(s.erase i) = 2 by omega) with h|h|h
  · refine ⟨e 0,one_ne_zero,?_⟩
    simp [card_eq_zero.mp h]
  · obtain ⟨j,hj⟩ := card_eq_one.mp h
    refine ⟨e 1 - x j • e 0,?_,?_⟩
    · have n := (other j (by simp [hj])).1
      change x i - x j * 1 ≠ 0
      simpa only [mul_one] using n
    · intro b hb
      rw [hj,mem_singleton] at hb
      subst b
      change x j - x j * 1 = 0
      rw [mul_one,sub_self]
  obtain ⟨j,l,_,hl⟩ := card_eq_two.mp h
  let f := e 3 - x j • e 2 - y l • e 1 + (x j * y l) • e 0
  have ev (a) : f (segrePt (x a) (y a)) = (x a-x j)*(y a-y l) := by
    change x a * y a - x j * y a - y l * x a + x j * y l * 1 = _
    ring
  refine ⟨f,?_,?_⟩
  · rw [ev]
    exact mul_ne_zero (other j (by simp [hl])).1 (other l (by simp [hl])).2
  intro b hb
  rw [ev]
  rw [hl,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl <;> simp

private theorem cnTriple {x y : I → K} (hx : Function.Injective x) (hy : Function.Injective y)
    (s : Finset I) :
    min 3 (#s) ≤ finrank K (cnSpan (fun i => segrePt (x i) (y i)) s) := by
  let v (i) := segrePt (x i) (y i)
  obtain ⟨t,ht,sz⟩ := exists_subset_card_eq (min_le_right 3 (#s))
  have small : #t ≤ 3 := by omega
  have li : LinearIndependent K (fun i : t => v i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c z i
    obtain ⟨f,n,k⟩ := cnIsolate hx hy t small i.val i.property
    have h := congrArg f z
    rw [map_sum,map_zero,sum_eq_single i] at h
    · rw [map_smul,smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right n
    · intro j _ ne
      rw [map_smul]
      have fj : f (v j.val) = 0 := k _ (mem_erase.mpr ⟨fun e => ne (Subtype.ext e),j.property⟩)
      rw [fj,smul_zero]
    · exact fun h => (h (mem_univ _)).elim
  have lower : #t ≤ finrank K (cnSpan v t) := by
    unfold cnSpan
    rw [Set.image_eq_range,← Fintype.card_coe]
    exact linearIndependent_iff_card_le_finrank_span.mp li
  rw [sz] at lower
  exact lower.trans (Submodule.finrank_mono (cnMono ht))

private def cnRank (v : I → CnV K) :=
  finrank K (span K (Set.range (fun i => sqSegre (v i))))

/-- A small dependent set contains at least six labels on a common plane. -/
private theorem cnCircuit (v : I → CnV K)
    (pos : ∀ t : Finset I, min 3 (#t) ≤ finrank K (cnSpan v t)) (s : Finset I)
    (low : cnRank v < #s) (hi : #s ≤ 7) :
    ∃ t ⊆ s, 6 ≤ #t ∧ finrank K (cnSpan v t) = 3 := by
  let sq (i) := sqSegre (v i)
  have dep : ¬ LinearIndependent K (fun i : s => sq i.val) := by
    intro l
    have a := linearIndependent_iff_card_le_finrank_span.mp l
    rw [Fintype.card_coe] at a
    apply Nat.not_le.mpr low
    apply a.trans
    apply Submodule.finrank_mono
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,eq,j,hj⟩ := dep
  let d (i : I) := if h : i ∈ s then c ⟨i,h⟩ else 0
  let t := s.filter (fun i => d i ≠ 0)
  have tsub : t ⊆ s := filter_subset _ _
  have tj : j.val ∈ t := mem_filter.mpr ⟨j.property,by simpa [d,j.property] using hj⟩
  have more : 0 < #t := card_pos.mpr ⟨_,tj⟩
  have hsum : ∑ i : t, d i.val • sq i.val = 0 := by
    rw [← sum_subtype t (p := fun a => a ∈ t) (fun _ => Iff.rfl) (fun a => d a • sq a)]
    unfold t
    rw [sum_filter_of_ne (p := fun a => d a ≠ 0) (fun a _ h => fun e => h (by rw [e,zero_smul]))]
    rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun a => a ∈ s) (fun _ => Iff.rfl) (fun a => d a • sq a)]
    simpa [d] using eq
  have h := tensorRankClaim (K := K) (fun i : t => v i.val) (fun i : t => v i.val)
    (fun i => d i.val) (fun i => (mem_filter.mp i.property).2) (by
      intro f
      have e := DFunLike.congr_fun hsum f
      rw [LinearMap.sum_apply,LinearMap.zero_apply] at e
      simpa only [LinearMap.smul_apply,sq,sqSegre,smulRight_apply,Dual.eval_apply,
        mul_smul] using e)
  rw [Fintype.card_coe] at h
  have u : finrank K (cnSpan v t) + finrank K (cnSpan v t) ≤ #t := by
    unfold cnSpan
    rw [Set.image_eq_range]
    exact h
  have a := pos t
  have b := card_le_card tsub
  exact ⟨t,tsub,by omega,by omega⟩

/-- Five original labels plus any bundle of R−4 outside labels would
force a new circuit with at least three of the five original labels.
Those three span the entire new circuit, a contradiction. -/
private theorem cnPlane [Fintype I] (v : I → CnV K)
    (pos : ∀ t : Finset I, min 3 (#t) ≤ finrank K (cnSpan v t))
    (many : 7 ≤ Fintype.card I) (tiny : cnRank v ≤ 6) :
    ∃ f : Dual K (CnV K), f ≠ 0 ∧
      5 + #(univ.filter (fun i => f (v i) ≠ 0)) ≤ cnRank v ∧
      ∃ t : Finset I, 6 ≤ #t ∧ ∀ i ∈ t, f (v i) = 0 := by
  obtain ⟨s,_,sz⟩ := exists_subset_card_eq (show cnRank v + 1 ≤ #(univ : Finset I) by
    rw [card_univ]; omega)
  obtain ⟨t,ts,more,rk⟩ := cnCircuit v pos s (by omega) (by omega)
  have dn := Subspace.finrank_add_finrank_dualAnnihilator_eq (cnSpan v t)
  rw [rk,show finrank K (CnV K) = 4 by rw [finrank_pi,Fintype.card_fin]] at dn
  obtain ⟨f,hf,ne⟩ := (Submodule.ne_bot_iff _).mp (show (cnSpan v t).dualAnnihilator ≠ ⊥ by
    intro e; rw [e,finrank_bot] at dn; omega)
  have ann : cnSpan v t ≤ ker f := fun _ h => mem_ker.mpr ((mem_dualAnnihilator f).mp hf _ h)
  have ft (i) (hi : i ∈ t) : f (v i) = 0 := mem_ker.mp (ann (subset_span ⟨i,hi,rfl⟩))
  refine ⟨f,ne,?_,t,more,ft⟩
  have tsz := card_le_card ts
  by_contra fail
  obtain ⟨u,ut,hu⟩ := exists_subset_card_eq (show 5 ≤ #t by omega)
  obtain ⟨w,wb,hw⟩ := exists_subset_card_eq
    (show cnRank v - 4 ≤ #(univ.filter (fun i => f (v i) ≠ 0)) by omega)
  have bad (i) (hi : i ∈ w) : f (v i) ≠ 0 := (mem_filter.mp (wb hi)).2
  have dis : Disjoint u w :=
    disjoint_left.mpr (fun i hi h => bad i h (ft i (ut hi)))
  have uw := card_union_of_disjoint dis
  obtain ⟨l,ls,hl,lr⟩ := cnCircuit v pos (u ∪ w) (by omega) (by omega)
  have bound := card_le_card (show l \ u ⊆ w from fun i h =>
    (mem_union.mp (ls (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2)
  have eq := card_sdiff_add_card_inter l u
  have sub : cnSpan v (l ∩ u) ≤ cnSpan v l := cnMono inter_subset_left
  have same : cnSpan v (l ∩ u) = cnSpan v l := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have a := Submodule.finrank_mono sub
    have b := pos (l ∩ u)
    omega
  have inside : cnSpan v l ≤ ker f := by
    rw [← same]
    exact (cnMono ((inter_subset_right (s₁:=l) (s₂:=u)).trans ut)).trans ann
  have lu : l ⊆ u := by
    intro i h
    rcases mem_union.mp (ls h) with b|b
    · exact b
    exact (bad i b (mem_ker.mp (inside (subset_span ⟨i,h,rfl⟩)))).elim
  have := card_le_card lu
  omega

private theorem cnFew {x : I → K} (hx : Function.Injective x) {a b : K}
    (nz : a ≠ 0 ∨ b ≠ 0) (t : Finset I) : #(t.filter (fun i => a+b*x i = 0)) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have m : b * x i = b * x j :=
    add_left_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  by_cases bn : b = 0
  · exact ((nz.resolve_right (not_not.mpr bn)) (by simpa [bn] using (mem_filter.mp hi).2)).elim
  exact hx (mul_left_cancel₀ bn m)

private theorem cnCover {x y : I → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (a b c d : K) (nab : a ≠ 0 ∨ b ≠ 0)
    (ncd : c ≠ 0 ∨ d ≠ 0) (t : Finset I) (many : 6 ≤ #t)
    (e : ∀ i ∈ t, (a+b*x i)*(c+d*y i) = 0) : False := by
  have h : t ⊆ (t.filter (fun i => a+b*x i = 0)) ∪ (t.filter (fun i => c+d*y i = 0)) := by
    intro i hi
    rcases mul_eq_zero.mp (e i hi) with m|m
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,m⟩)
  have l := (card_le_card h).trans (card_union_le _ _)
  have u := cnFew hx nab t
  have v := cnFew hy ncd t
  omega

private theorem cnDet {x y : I → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (a b c d : K)
    (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (t : Finset I) (many : 6 ≤ #t)
    (h : ∀ i ∈ t, a+b*x i+c*y i+d*(x i*y i) = 0) : a*d ≠ b*c := by
  intro e
  by_cases n : a ≠ 0
  · apply cnCover hx hy a b a c (.inl n) (.inl n) t many
    intro i hi
    calc
      _ = a*(a+b*x i+c*y i+d*(x i*y i))+(b*c-a*d)*(x i*y i) := by ring
      _ = 0 := by rw [h i hi,e]; ring
  by_cases m : b ≠ 0
  · apply cnCover hx hy a b b d (.inr m) (.inl m) t many
    intro i hi
    calc
      _ = b*(a+b*x i+c*y i+d*(x i*y i))+(a*d-b*c)*y i := by ring
      _ = 0 := by rw [h i hi,e]; ring
  apply cnCover hx hy c d 0 1 ((nz.resolve_left n).resolve_left m) (.inr one_ne_zero) t many
  intro i hi
  simp at n m
  subst a b
  calc
    _ = 0+0*x i+c*y i+d*(x i*y i) := by ring
    _ = 0 := h i hi

theorem conicClaim : ConicClaim := by
  intro K I _ _ x y many hx hy
  dsimp only
  intro tiny
  let v (i : I) := segrePt (x i) (y i)
  obtain ⟨f,ne,cap,t,many',ft⟩ := cnPlane v (cnTriple hx hy) many tiny
  let z (i : Fin 4) := f (Pi.single i 1)
  have eval (u : CnV K) : f u = z 0*u 0+z 1*u 1+z 2*u 2+z 3*u 3 := by
    have ex : (∑ i, u i • (Pi.single i 1 : CnV K)) = u := by
      funext b
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [←ex]
    rw [map_sum, Fin.sum_univ_four]
    simp only [map_smul,smul_eq_mul,z,mul_comm]
  have nz : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply ne
    apply LinearMap.ext
    intro u
    rw [eval]
    simp [hn]
  have fv (i) : f (v i) = z 0+z 1*x i+z 2*y i+z 3*(x i*y i) := by
    rw [eval]
    change z 0*1+z 1*x i+z 2*y i+z 3*(x i*y i) = _
    rw [mul_one]
  refine ⟨z 0,z 1,z 2,z 3,cnDet hx hy _ _ _ _ nz t many' (fun i hi =>
    (fv i).symm.trans (ft i hi)),?_⟩
  simp_rw [fv] at cap
  exact cap
end F21
