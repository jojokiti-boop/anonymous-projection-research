import Data25Target
import Side25
import Symmetry25
open Module LinearMap F18 F19 F20 F21 F22 F23 F24
open scoped Classical
noncomputable section
namespace F25

private theorem counts25 {k : ℕ} (l : Fin (2*k) → ℕ) (small : ∀ i,l i ≤ 2) :
    let n := (Finset.univ.filter (fun i => l i = 1)).card
    let z := (Finset.univ.filter (fun i => l i = 0)).card
    (∑ i,l i) + (n + 2*z) = 4*k := by
  intro n z
  have sum1 : ∑ i, (if l i = 1 then 1 else 0 : ℕ) = n := by
    rw [← Finset.sum_filter]
    simp [n]
  have sum0 : ∑ i, (if l i = 0 then 2 else 0 : ℕ) = 2*z := by
    rw [← Finset.sum_filter]
    simp [z,mul_comm]
  rw [← sum1,← sum0,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin (2*k), (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have := small i
      split_ifs <;> omega
    _ = _ := by simp; omega

set_option maxHeartbeats 1600000 in
theorem dataClaim : DataClaim := by
  intro k _ H J hi C c b hb null A B twin da sa L M x y
  have ia : image23 C H A := twin.2.2.2.1.2.2.2
  have ib : image23 C J B := twin.2.2.2.2.1.2.2.2
  have db : finrank ℝ (range B) = 4 := twin.2.2.2.2.2.1.symm.trans da
  have sb := (match24 H J C A B twin b hb).symm.trans sa
  obtain ⟨q,eq,_⟩ := perfect25 (range A) b da ((restrictedRank24 b A).trans sa)
  obtain ⟨t,et,_⟩ := perfect25 (range B) b db ((restrictedRank24 b B).trans sb)
  have sx := buildSide25 H hi C A ia b hb null da q eq
  have sy := buildSide25 J twin.1 C B ib b hb null db t et
  obtain ⟨ortho,_,form⟩ := twin.2.2.2.2.2.2.2.2 b null
  have orth : ∀ u ∈ range A, ∀ v ∈ range B, b u v = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ortho A ia.1 u v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := form (by rw [da]; simp [Slots23])
  obtain ⟨f,inj,van⟩ := tangentPair24 C (range A) (range B) b da db orth null
  let D := range f
  have dD : finrank ℝ D = finrank ℝ (tangent22 C (range A)) := finrank_range_of_inj inj
  obtain ⟨meet,test,prop⟩ := transportClaim H J C c A B twin
  have same (i) : finrank ℝ (L i) = finrank ℝ (M i) := by
    have ra := slice43 A (C i)
    have rb := slice43 B (C i)
    have cmp := twin.2.2.2.2.2.2.1 i
    rw [cmp,twin.2.2.2.2.2.1] at ra
    exact Nat.add_left_cancel (ra.trans rb.symm)
  let d := finrank ℝ (ker (incidence C H))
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
  have se : ∑ i, finrank ℝ (range A ⊓ ker (C i) : Submodule ℝ Space23) =
      ∑ i,finrank ℝ (L i) := Finset.sum_congr rfl (fun i _ => sliceDim25 A (C i))
  rw [se] at bal
  change finrank ℝ (tangent22 C (range A)) + k*4 + (∑ i, finrank ℝ (L i)) = 2*k*4 + d at bal
  refine ⟨q,t,D,sx,sy,⟨same,meet,test,prop,?_,by rw [dD]; exact ev,?_⟩,dD,?_⟩
  · rintro _ ⟨g,rfl⟩ i u hu v hv
    exact van g i u v hu hv
  · change 4*k+1 ≤ finrank ℝ D + ∑ i, finrank ℝ (L i)
    rw [dD]
    omega
  intro P tg stab
  let n := (Finset.univ.filter (fun i => finrank ℝ (L i) = 1)).card
  let z := (Finset.univ.filter (fun i => finrank ℝ (L i) = 0)).card
  have ci : (∑ i,finrank ℝ (L i)) + (n+2*z) = 4*k :=
    counts25 (fun i => finrank ℝ (L i)) sx.small
  have e : finrank ℝ (tangent22 C (range A)) = n + 2*z + d := by omega
  have bound : finrank ℝ P + 2*z ≤ n :=
    symmetryClaim A H C b.toLinearMap q eq null ia.1 da e P tg stab
  change finrank ℝ P < finrank ℝ D
  rw [dD]
  omega
end F25
