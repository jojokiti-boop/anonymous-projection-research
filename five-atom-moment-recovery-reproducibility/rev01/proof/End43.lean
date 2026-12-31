import End43Target
import Plane24
import RadBound24

open Module LinearMap F18 F19 F20 F21 F22 F23
noncomputable section
namespace F24

private theorem count43 {k : ℕ} (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 2) :
    ∑ i, a i ≤ 2*k + (Finset.univ.filter (fun i => a i = 2)).card := by
  calc
    _ ≤ ∑ i, (1 + if a i = 2 then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := ha i
      split <;> omega
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The rank profile controls the whole slice, even if its observed
column happens to vanish. -/
private theorem slice43 {k : ℕ} (A : RMap (Fin k) Slots23)
    (C : RMap Slots23 Labels) :
    finrank ℝ (range (C.comp A)) +
    finrank ℝ ((ker C).comap (range A).subtype) = finrank ℝ (range A) := by
  have eq := (C.comp (range A).subtype).finrank_range_add_finrank_ker
  rw [range_comp,Submodule.range_subtype,ker_comp] at eq
  rw [range_comp]
  exact eq

private theorem lower43 {k : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (p : Finset (Fin (2*k))) (L : Fin (2*k) → Submodule ℝ X)
    (pl : ∀ i ∈ p, finrank ℝ (L i) = 2)
    (hi : k ≤ p.card → finrank ℝ (⨆ i : p, L i.val : Submodule ℝ X) = 4)
    (mid : p.card = k - 1 → 3 ≤ finrank ℝ (⨆ i : p, L i.val : Submodule ℝ X)) :
    let n := finrank ℝ (⨆ i ∈ p, L i : Submodule ℝ X)
    (0 < p.card → 2 ≤ n) ∧ (k-1 ≤ p.card → 3 ≤ n) := by
  intro n
  have en : n = finrank ℝ (⨆ i : p, L i.val : Submodule ℝ X) := by rw [iSup_subtype]
  constructor
  · intro pos
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    rw [en]
    apply (pl i hi).ge.trans
    exact Submodule.finrank_mono (le_iSup (fun j : p => L j.val) ⟨i,hi⟩)
  · intro h
    rw [en]
    by_cases b : k ≤ p.card
    · rw [hi b]; omega
    · exact mid (by omega)

/-- For no planes use the ordinary product bound. With at least one plane,
the two spans each contribute two dimensions. With k−1 or more planes,
both contribute at least three. -/
private theorem contradiction43 (k D R d l p m n : ℕ) (hk : 4 ≤ k) (hd : 1 ≤ d)
    (ev : Even D) (bal : D + k*4 + l = 2*k*4 + d) (count : l ≤ 2*k+p)
    (strict : p+1 ≤ k+d) (r : 6 ≤ R) (rr : k = 4 → 7 ≤ R)
    (bound : D+R ≤ 16) (pl : D+R+m+n ≤ 17)
    (lm : (0 < p → 2 ≤ m) ∧ (k-1 ≤ p → 3 ≤ m))
    (ln : (0 < p → 2 ≤ n) ∧ (k-1 ≤ p → 3 ≤ n)) : False := by
  obtain ⟨v,hv⟩ := ev
  have large : k + 1 ≤ D := by omega
  by_cases zero : p = 0
  · by_cases four : k = 4
    · have := rr four
      omega
    · omega
  have hm := lm.1 (by omega)
  have hn := ln.1 (by omega)
  have many : k - 1 ≤ p := by omega
  have h1 := lm.2 many
  have h2 := ln.2 many
  omega

set_option maxHeartbeats 2200000 in
theorem end43Claim : End43Claim := by
  classical
  intro k hk H J hi C b _ null A B twin da ev P Q hp hq wp lp _ lq R r rr
  let S := range A
  let T := range B
  let L := fun i => (ker (C i)).comap S.subtype
  let M := fun i => (ker (C i)).comap T.subtype
  let x := fun i => A.rangeRestrict (H i)
  let y := fun i => B.rangeRestrict (J i)
  let a := fun i => finrank ℝ (S ⊓ ker (C i) : Submodule ℝ Space23)
  let D := finrank ℝ (tangent22 C S)
  let d := finrank ℝ (ker (incidence C H))
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have eqST : finrank ℝ S = finrank ℝ T := twin.2.2.2.2.2.1
  have db : finrank ℝ T = 4 := eqST.symm.trans da
  have orth : ∀ u ∈ S, ∀ v ∈ T, b u v = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact (twin.2.2.2.2.2.2.2.2 b null).1 A ia.1 u v
  have slice (i) : a i = finrank ℝ (L i) := by
    have e := S.finrank_map_subtype_eq (L i)
    unfold L at e
    rw [Submodule.map_comap_eq, Submodule.range_subtype] at e
    exact e
  have same (i) : finrank ℝ (L i) = finrank ℝ (M i) := by
    have ra := slice43 A (C i)
    have rb := slice43 B (C i)
    have cmp := twin.2.2.2.2.2.2.1 i
    rw [cmp,twin.2.2.2.2.2.1] at ra
    exact Nat.add_left_cancel (ra.trans rb.symm)
  have nulL (i) := lp (L i) (fun u hu v hv => null i _ _ hu hv)
  have nulM (i) := lq (M i) (fun u hu v hv => null i _ _ hu hv)
  let p := Finset.univ.filter (fun i => a i = 2)
  have pl (i) (h : i ∈ p) : finrank ℝ (L i) = 2 :=
    (slice i).symm.trans (Finset.mem_filter.mp h).2
  have pm (i) (h : i ∈ p) : finrank ℝ (M i) = 2 := (same i).symm.trans (pl i h)
  have hl (i) (h : i ∈ p) : ker P ≤ L i := (nulL i).2 (pl i h)
  have hm (i) (h : i ∈ p) : ker Q ≤ M i := (nulM i).2 (pm i h)
  obtain ⟨w,nw,hw⟩ := wp
  have strict := planeStrictClaim H C A da ia.1 p ⟨w,nw,fun i h => hl i h hw⟩
  have pa := planeClaim hk H (sparkArrayClaim H hi) C A da ia.1 p
  have pb := planeClaim hk J (sparkArrayClaim J twin.1) C B db ib.1 p
  have lm := lower43 p L pl pa.2.1 pa.2.2
  have ln := lower43 p M pm pb.2.1 pb.2.2
  have d3 : finrank ℝ (Fin 3 → ℝ) = 3 := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨bound,planes⟩ := radBoundClaim C S T b da db orth null P Q hp hq d3 d3 x y ia.1 ib.1
  have big := planes p hl hm
  have count := count43 a (fun i => (slice i).le.trans (nulL i).1)
  have nz : A ≠ 0 := by
    intro az
    rw [az,range_zero,finrank_bot] at da
    contradiction
  have hd : 0 < d := by
    apply (finrank_pos_iff (R := ℝ) (M := ker (incidence C H))).mpr
    apply Submodule.nontrivial_iff_ne_bot.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨A,mem_ker.mpr (funext ia.1),nz⟩
  have bal := ia.2.2.2.2.1
  rw [finrank_pi,Fintype.card_fin,Fintype.card_fin,da] at bal
  exact contradiction43 k D R d (∑ i,a i) p.card (finrank ℝ (⨆ i ∈ p, L i : Submodule ℝ S))
    (finrank ℝ (⨆ i ∈ p, M i : Submodule ℝ T)) hk hd ev bal count strict r rr bound big lm ln

end F24
