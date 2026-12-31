import Orth25
import Data25Target
import Transfer25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

variable {k : ℕ}
private theorem spread (H : Arr23 k) (fs : fullSpark21 (K := ℝ) k H)
    (A : RMap (Fin k) Slots23) (rank : finrank ℝ (range A) = 4)
    (p : Finset (Fin (2*k))) :
    min k p.card + 4 ≤ finrank ℝ (Submodule.span ℝ
      ((fun i => A.rangeRestrict (H i)) '' (p : Set _))) + k := by
  let U := Submodule.span ℝ ((fun i => A.rangeRestrict (H i)) '' (p : Set _))
  obtain ⟨s,sub,cs⟩ := Finset.exists_subset_card_eq (min_le_right k p.card)
  let P := Submodule.span ℝ (Set.range (fun i : s => H i.val))
  have large : min k p.card ≤ finrank ℝ P := by
    have h := linearIndependent_iff_card_le_finrank_span.mp
      (fs s (cs.le.trans (min_le_left _ _)))
    rw [Fintype.card_coe,cs] at h
    exact h
  let B := A.rangeRestrict.comp P.subtype
  have ub : range B ≤ U := by
    have le : P ≤ U.comap A.rangeRestrict := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      exact Submodule.subset_span ⟨i.val,sub i.property,rfl⟩
    rintro _ ⟨v,rfl⟩
    exact le v.property
  have kb : (ker B).map P.subtype ≤ ker A := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hv))
  have dk := Submodule.finrank_mono kb
  rw [Submodule.finrank_map_subtype_eq] at dk
  have dr := Submodule.finrank_mono ub
  have rk := A.finrank_range_add_finrank_ker
  rw [rank,finrank_pi,Fintype.card_fin] at rk
  have balance := B.finrank_range_add_finrank_ker
  change min k p.card + 4 ≤ finrank ℝ U + k
  omega


theorem slice43 {k : ℕ} (A : RMap (Fin k) Slots23)
    (C : RMap Slots23 Labels) :
    finrank ℝ (range (C.comp A)) +
    finrank ℝ ((ker C).comap (range A).subtype) = finrank ℝ (range A) := by
  have eq := (C.comp (range A).subtype).finrank_range_add_finrank_ker
  rw [range_comp,Submodule.range_subtype,ker_comp] at eq
  rw [range_comp]
  exact eq



theorem perfect25 (S : Submodule ℝ Space23) (b : Pair23) (dim : finrank ℝ S = 4)
    (rank : finrank ℝ (range (restrict24 b S)) = 4) :
    ∃ q : S ≃ₗ[ℝ] Dual ℝ S, (∀ x y : S, q x y = b x.val y.val) ∧
    (∀ x ∈ S, (∀ y ∈ S, b x y = 0) → x = 0) := by
  let P := restrict24 b S
  have e := P.finrank_range_add_finrank_ker
  change finrank ℝ (range P) = 4 at rank
  have hker : ker P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have inj := ker_eq_bot.mp hker
  have sur : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  refine ⟨LinearEquiv.ofBijective P ⟨inj,sur⟩,fun _ _ => rfl,?_⟩
  intro x hx h
  have z : (⟨x,hx⟩ : S) = 0 := inj (by
    rw [map_zero]
    apply LinearMap.ext
    intro y
    exact h _ y.property)
  exact congrArg Subtype.val z

theorem sliceDim25 (A : RMap (Fin k) Slots23) (C : RMap Slots23 Labels) :
    finrank ℝ (range A ⊓ ker C : Submodule ℝ Space23) =
    finrank ℝ (slice25 (range A) C) := by
  have e := (range A).finrank_map_subtype_eq (slice25 (range A) C)
  unfold slice25 at e
  rw [Submodule.map_comap_eq,Submodule.range_subtype] at e
  exact e

theorem buildSide25 (H : Arr23 k) (hi : Function.Injective (atArray H))
    (C : Fin (2*k) → RMap Slots23 Labels) (A : RMap (Fin k) Slots23)
    (ia : image23 C H A) (b : Pair23) (hb : splitRat23 b)
    (null : ∀ i x y, C i x = 0 → C i y = 0 → b x y = 0)
    (da : finrank ℝ (range A) = 4) (q : range A ≃ₗ[ℝ] Dual ℝ (range A))
    (eq : ∀ x y : range A, q x y = b x.val y.val) :
    Side25 k (A.rangeRestrict ∘ H) (fun i => slice25 (range A) (C i)) q := by
  let x := A.rangeRestrict ∘ H
  let L := fun i => slice25 (range A) (C i)
  have nul (i) : ∀ a ∈ L i, ∀ d ∈ L i, q a d = 0 := by
    intro a ha d hd
    rw [eq]
    exact null i a.val d.val ha hd
  have sp (p : Finset (Fin (2*k))) : min k p.card + 4 ≤
      finrank ℝ (Submodule.span ℝ (x '' (p : Set _))) + k := spread H (sparkArrayClaim H hi) A da p
  refine ⟨da,fun u v => by rw [eq,eq,hb.2.1],nul,ia.1,fun i => small25 q _ da (nul i),?_,sp,?_⟩
  · intro i
    change x i = 0 ↔ L i = ⊥
    refine ⟨fun z => bot_unique ?_,?_⟩
    · intro a ha
      change a = 0
      apply Subtype.ext
      exact (ia.2.2.2.2.2.1.1 i).mp (congrArg Subtype.val z) a.val a.property ha
    · intro e
      have mem : x i ∈ L i := ia.1 i
      rw [e] at mem
      exact mem
  intro U du
  let p := Finset.univ.filter (fun i => x i ∈ U)
  have sub : Submodule.span ℝ (x '' (p : Set _)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have le := Submodule.finrank_mono sub
  specialize sp p
  change p.card + 4 ≤ _
  omega

end F25
