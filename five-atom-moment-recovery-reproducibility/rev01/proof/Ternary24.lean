import Ternary24Target
import Graph24
import Count24
import Param24
import MarkFrame24
import Flow24
open Module LinearMap F18 F19 F20 F21 F22 F23
open scoped Classical
noncomputable section
namespace F24

private theorem extendMarks {I : Type} [Fintype I] (ok : I → Prop) (u : I → ℝ)
    (s : Finset I) (nz : ∀ i ∈ s, ok i) (inj : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) :
    ∃ t : Finset I, s.card ≤ t.card ∧ (∀ i ∈ t, ok i) ∧
      (∀ i ∈ t, ∀ j ∈ t, u i = u j → i = j) ∧ ∀ i, ok i → ∃ j ∈ t, u i = u j := by
  let pool : Finset (Finset I) := Finset.univ.filter (fun t =>
     (∀ i ∈ t, ok i) ∧ (∀ i ∈ t, ∀ j ∈ t, u i = u j → i = j))
  have hs : s ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz,inj⟩
  obtain ⟨t,ht,hi⟩ := Finset.exists_max_image pool Finset.card ⟨s,hs⟩
  obtain ⟨good,dist⟩ := (Finset.mem_filter.mp ht).2
  refine ⟨t,hi s hs,good,dist,?_⟩
  intro i ho
  by_contra fail
  have out : i ∉ t := fun h => fail ⟨i,h,rfl⟩
  have add : insert i t ∈ pool := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact ho
      · exact good j h
    intro j hj l hl e
    rcases Finset.mem_insert.mp hj with hj|hj <;> rcases Finset.mem_insert.mp hl with hl|hl
    · exact hj.trans hl.symm
    · exact (fail ⟨l,hl,by rw [← hj,e]⟩).elim
    · exact (fail ⟨j,hj,by rw [← hl,e]⟩).elim
    · exact dist j hj l hl e
  have bad := hi _ add
  rw [Finset.card_insert_of_notMem out] at bad
  omega

private theorem markEq24 {I X : Type} [AddCommGroup X] [Module ℝ X]
    (x : I → X) (e : X ≃ₗ[ℝ] (Fin 3 → ℝ)) (u c : I → ℝ)
    (h : ∀ i, e (x i) = c i • sq24 (u i))
    (i j) (nz : x i ≠ 0) (nz' : x j ≠ 0) :
    u i = u j ↔ ∃ a : ℝ, x j = a • x i := by
  have ne (l) (no : x l ≠ 0) : c l ≠ 0 := by
    intro hc
    exact no (e.injective (by rw [h,hc,zero_smul,map_zero]))
  constructor
  · intro eq
    refine ⟨c j * (c i)⁻¹,e.injective ?_⟩
    rw [map_smul, h, h,eq,mul_smul,inv_smul_smul₀ (ne i nz)]
  rintro ⟨a,ha⟩
  have hh := congrArg e ha
  rw [map_smul,h,h,smul_smul] at hh
  have t := congrFun hh 0
  have s := congrFun hh 1
  simp [sq24] at t s
  rw [← t] at s
  exact (mul_left_cancel₀ (ne j nz') s).symm

theorem span24 {k : ℕ} (hk : 0 < k) (H : Arr23 k)
    (hi : Function.Injective (atArray H)) : Submodule.span ℝ (Set.range H) = ⊤ := by
  obtain ⟨e,c,_⟩ := galeArrayClaim hk H hi
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨arrayLeft21 i, (c i).symm⟩

private theorem probeZero24 {X I : Type} [AddCommGroup X] [Module ℝ X]
    (q : X ≃ₗ[ℝ] Dual ℝ X) (x : I → X) (sp : Submodule.span ℝ (Set.range x) = ⊤) (i) :
    x i = 0 ↔ ∀ j, q (x i) (x j) = 0 := by
  refine ⟨fun h j => by rw [h,map_zero,zero_apply],?_⟩
  intro h
  have sub : Submodule.span ℝ (Set.range x) ≤ ker (q (x i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  rw [sp] at sub
  exact q.injective ((ker_eq_top.mp (top_unique sub)).trans (map_zero q).symm)

set_option maxHeartbeats 1200000 in
theorem ternaryClaim : TernaryClaim := by
  intro k X Y _ _ _ _ _ _ hk dx dy H J hi opp sp P Q ps qs q t sym sy x y di dj gram
  have sx : Submodule.span ℝ (Set.range x) = ⊤ := by
    unfold x
    rw [Set.range_comp, ← Submodule.map_span, span24 (by omega) H hi,Submodule.map_top,
      range_eq_top.mpr ps]
  have sy' : Submodule.span ℝ (Set.range y) = ⊤ := by
    unfold y
    rw [Set.range_comp, ← Submodule.map_span, sp,Submodule.map_top,range_eq_top.mpr qs]
  have act : ∃ i, x i ≠ 0 := by
    by_contra! bad
    have z : Submodule.span ℝ (Set.range x) = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact bad i
    rw [sx] at z
    have a := congrArg (fun S : Submodule ℝ X => finrank ℝ S) z
    simp [dx] at a
  have m := flowClaim H hi P ps q sym di
  obtain ⟨s,sz,nz,dif⟩ := eightClaim hk dx q sym H P ps di (by
    intro F
    obtain ⟨Z,h,g⟩ := m F
    exact ⟨Z,h,fun i j _ => g i j⟩) act
  refine ⟨markFrameClaim dx q sym x sx di s sz nz dif,?_⟩
  obtain ⟨e,u,c,hx⟩ := paramClaim dx q sym x sx di
  obtain ⟨f,v,d,hy⟩ := paramClaim dy t sy y sy' dj
  have zz (i) : x i = 0 ↔ y i = 0 := by
    rw [probeZero24 q x sx i,probeZero24 t y sy' i]
    exact forall_congr' (gram i)
  have comp (i j) (ni : x i ≠ 0) (nj : x j ≠ 0) : u i = u j ↔ v i = v j := by
    have yi := mt (zz i).mpr ni
    have yj := mt (zz j).mpr nj
    rw [markEq24 x e u c hx i j ni nj,markEq24 y f v d hy i j yi yj,
       ← nullPairClaim dx q sym _ _ ni (di i) (di j), ← nullPairClaim dy t sy _ _ yi (dj i) (dj j)]
    exact gram i j
  have dist : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j := by
    intro i a j b heq
    obtain ⟨l,hl⟩ := (markEq24 x e u c hx i j (nz _ a) (nz _ b)).mp heq
    exact (dif j b i a l hl).symm
  obtain ⟨r,le,on,sep,cover⟩ := extendMarks (fun i => x i ≠ 0) u s nz dist
  have sums (b : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : ∑ i, b (x i) (y i) = 0 :=
    opp ((b.comp P).compl₂ Q)
  obtain ⟨a,b⟩ := graphClaim x y e f u v c d hx hy zz comp sums
    (traceClaim H J hi opp sp P Q ps qs q sym di) r (by omega) on sep cover
  refine ⟨a,fun h => b ?_⟩
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  have bound := Finset.card_le_univ r
  rw [Fintype.card_fin] at bound
  omega

end F24
