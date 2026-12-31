import Lower20Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

noncomputable section
namespace F20
open F18 LinearMap Module Finset

private abbrev LowerVec (k : ℕ) := Fin k → ℝ
variable {k m : ℕ}
private def row (u : LowerVec k) : LowerVec k →ₗ[ℝ] ℝ where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_left_comm c, mul_sum]

private theorem van (H : Fin m → LowerVec k) (s : Finset (Fin m)) (hs : #s < k) :
    ∃ x : LowerVec k, x ≠ 0 ∧ ∀ i ∈ s, row (H i) x = 0 := by
  let f : LowerVec k →ₗ[ℝ] (↥s → ℝ) := LinearMap.pi (fun i : s => row (H i))
  have lt : finrank ℝ (↥s → ℝ) < finrank ℝ (LowerVec k) := by
    simpa only [LowerVec,finrank_pi,Fintype.card_coe,Fintype.card_fin] using hs
  obtain ⟨x,hx,n⟩ := (Submodule.ne_bot_iff _).mp
    (ker_ne_bot_of_finrank_lt (f := f) lt)
  exact ⟨x,n,fun i hi => congrFun (mem_ker.mp hx) ⟨i,hi⟩⟩

private def works (H : Fin m → LowerVec k) : Prop :=
  ∀ X Y : Fin 3 → LowerVec k, agree (unitMass 3) (reports H X) (reports H Y) →
    moments (unitMass 3) X Y

private theorem two (H : Fin m → LowerVec k) (good : works H) (x y : LowerVec k)
    (nx : x ≠ 0) (ny : y ≠ 0) (cov : ∀ i, row (H i) x = 0 ∨ row (H i) y = 0) : False := by
  have e : moments (unitMass 3) ![x+y,0,0] ![x,y,0] := by
    apply good
    intro j t
    change (∑ i : Fin 3, if row (H j) (![x+y,0,0] i) = t then (1:ℝ) else 0) =
      ∑ i : Fin 3, if row (H j) (![x,y,0] i) = t then (1:ℝ) else 0
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    let f (x : LowerVec k) := if row (H j) x = t then (1:ℝ) else 0
    change f (x+y) + f 0 + f 0 = f x + f y + f 0
    rcases cov j with h|h <;> simp [f,h,add_comm]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ny
  change x a ≠ 0 at ha
  change y b ≠ 0 at hb
  have cross (i j) : x i * y j + y i * x j = 0 := by
    have v := e i j
    unfold equalSum at v
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at v
    change 1*((x+y) i*(x+y) j) + 1*(0*0) + 1*(0*0) = 1*(x i*x j)+1*(y i*y j)+1*(0*0) at v
    simp at v
    calc
      _ = (x i + y i) * (x j + y j) - (x i * x j + y i * y j) := by ring
      _ = 0 := sub_eq_zero.mpr v
  have ya : y a = 0 := by
    have g : (2 : ℝ) * (x a * y a) = 0 := by
      calc
        _ = x a * y a + y a * x a := by ring
        _ = 0 := cross a a
    exact (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left two_ne_zero)).resolve_left ha
  have h := cross a b
  rw [ya,zero_mul,add_zero] at h
  exact mul_ne_zero ha hb h

private theorem normal (H : Fin (2*k-1) → LowerVec k) (good : works H) (s : Finset (Fin (2*k-1)))
    (hs : #s = k-1) (c) (hc : c ∉ s) (hk : 3 ≤ k) :
    ∃ x, (∀ i ∈ s, row (H i) x = 0) ∧ row (H c) x = 1 ∧
      ∀ i ∉ s, row (H i) x ≠ 0 := by
  obtain ⟨x,n,z⟩ := van H s (by omega)
  have off (i) (hi : i ∉ s) : row (H i) x ≠ 0 := by
    intro h
    obtain ⟨y,n',z'⟩ := van H (insert i s)ᶜ (by
      rw [card_compl,card_insert_of_notMem hi,Fintype.card_fin]; omega)
    apply two H good x y n n'
    intro j
    by_cases b : j ∈ insert i s
    · rcases mem_insert.mp b with rfl|hj
      · exact .inl h
      exact .inl (z j hj)
    exact .inr (z' _ (mem_compl.mpr b))
  refine ⟨(row (H c) x)⁻¹ • x,?_,?_,?_⟩
  · intro i hi
    simp [z i hi]
  · simp [off c hc]
  · intro i hi
    simp [off c hc, off i hi]

private theorem pair (X Y : Fin 3 → LowerVec k) (h : moments (unitMass 3) X Y)
    (u v : LowerVec k) :
    (∑ i, row u (X i) * row v (X i)) = ∑ i, row u (Y i) * row v (Y i) := by
  have ex (A : Fin 3 → LowerVec k) : (∑ i, row u (A i) * row v (A i)) =
      ∑ a, ∑ b, u a * v b * (∑ i, A i a * A i b) := by
    change (∑ i, (∑ a, u a * A i a) * ∑ b, v b * A i b) = _
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    ring
  rw [ex X,ex Y]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have t := h a b
  simp only [equalSum,unitMass,one_mul] at t
  rw [t]

private theorem exchange (H : Fin m → LowerVec k) (good : works H)
    (p d q e : LowerVec k) (a t : Fin m)
    (hat : row (H a) p ≠ 0) (hda : row (H a) d = 0) (hqa : row (H a) q = 0)
    (hpt : row (H t) p = 0) (hdt : row (H t) d ≠ 0) (hqt : row (H t) q = 0)
    (rule : ∀ i, ((row (H i) p = 0 ∨ row (H i) d = 0) ∧
                  (row (H i) q = 0 ∨ row (H i) e = 0)) ∨
       (row (H i) p = 1 ∧ row (H i) d = 1 ∧ row (H i) q = 1 ∧ row (H i) e = 1)) :
    False := by
  have h : moments (unitMass 3) ![p,-d,q-e] ![q,-e,p-d] := by
    apply good
    intro j s
    let f (x : LowerVec k) := if row (H j) x = s then (1:ℝ) else 0
    unfold unitMass reports
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change f p + f (-d) + f (q-e) = f q + f (-e) + f (p-d)
    rcases rule j with ⟨h1|h1,h2|h2⟩|⟨h1,h2,h3,h4⟩
    all_goals simp only [f,map_sub,map_neg,h1,h2]
    all_goals try simp only [h3,h4]
    all_goals try simp only [zero_sub,sub_zero,neg_zero]
    all_goals ring
  have v := pair _ _ h (H a) (H t)
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at v
  let g (x : LowerVec k) := row (H a) x * row (H t) x
  change g p + g (-d) + g (q-e) = g q + g (-e) + g (p-d) at v
  simp only [g,map_sub,map_neg,hda,hqa,hpt,hqt,mul_zero,zero_mul,
    neg_zero,zero_add,add_zero,zero_sub,sub_zero] at v
  exact mul_ne_zero hat (neg_ne_zero.mpr hdt) (add_left_cancel (v.symm.trans (add_zero _).symm))

private theorem exactWidth (hk : 3 ≤ k) (H : Fin (2*k-1) → LowerVec k) (good : works H) :
    False := by
  let I := Fin (2*k-1)
  let c : I := ⟨0,by omega⟩
  let W := (univ : Finset I).erase c
  have cw : #W = 2*k-1-1 := by
    rw [show W = _ from rfl,card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin]
  obtain ⟨A,aw,hA⟩ := exists_subset_card_eq (show k-1 ≤ #W by omega)
  let B := W \ A
  have hB : #B = k-1 := by
    unfold B
    rw [card_sdiff_of_subset aw,cw,hA]
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #B by omega)
  obtain ⟨t,ht,nt⟩ := exists_mem_ne (show 1 < #A by omega) b
  have ca : c ∉ A := fun h => notMem_erase c _ (aw h)
  have cb : c ∉ B := fun h => notMem_erase c _ (mem_sdiff.mp h).1
  have na : a ∉ A := (mem_sdiff.mp ha).2
  have nb : b ∉ B := fun h => (mem_sdiff.mp h).2 hb
  have Ac : #(insert a (A.erase b)) = k-1 := by
    rw [card_insert_of_notMem (fun h => na (mem_erase.mp h).2),card_erase_of_mem hb,hA]
    omega
  have Bc : #(insert b (B.erase a)) = k-1 := by
    rw [card_insert_of_notMem (fun h => nb (mem_erase.mp h).2),card_erase_of_mem ha,hB]
    omega
  obtain ⟨p,pA,pc,op⟩ := normal H good A hA c ca hk
  obtain ⟨d,dB,dc,od⟩ := normal H good B hB c cb hk
  obtain ⟨q,qA,qc,_⟩ := normal H good _ Ac c (by
    simp [ca,show c ≠ a from fun h => cb (h.symm ▸ ha)]) hk
  obtain ⟨e,eB,ec,_⟩ := normal H good _ Bc c (by
    simp [cb,show c ≠ b from fun h => ca (h.symm ▸ hb)]) hk
  apply exchange H good p d q e a t (op a na) (dB a ha) (qA a (mem_insert_self ..))
    (pA t ht) (od t (fun h => (mem_sdiff.mp h).2 ht))
    (qA t (mem_insert_of_mem (mem_erase.mpr ⟨nt,ht⟩)))
  intro i
  by_cases h : i = c
  · subst i
    exact .inr ⟨pc,dc,qc,ec⟩
  left
  by_cases j : i ∈ A
  · refine ⟨.inl (pA i j),?_⟩
    by_cases r : i = b
    · subst i
      exact .inr (eB b (mem_insert_self ..))
    exact .inl (qA i (mem_insert_of_mem (mem_erase.mpr ⟨r,j⟩)))
  have l : i ∈ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,mem_univ _⟩,j⟩
  refine ⟨.inr (dB i l),?_⟩
  by_cases r : i = a
  · subst i
    exact .inl (qA a (mem_insert_self ..))
  exact .inr (eB i (mem_insert_of_mem (mem_erase.mpr ⟨r,l⟩)))

theorem tripleClaim : TripleClaim := by
  intro k m hk hm H
  by_contra hn
  let G (j : Fin (2*k-1)) := if hj : j.val < m then H ⟨j.val,hj⟩ else 0
  apply exactWidth hk G
  intro X Y h
  by_contra bad
  apply hn
  refine ⟨X,Y,?_,bad⟩
  intro j t
  let i := j.castLE hm
  have g : G i = H j := by simp [G,i]
  have f (A : Fin 3 → LowerVec k) : reports H A j = reports G A i := by
    funext l
    unfold reports
    rw [g]
  rw [f X,f Y]
  exact h i t

theorem lowerClaim : LowerClaim := by
  intro k m hk hm H
  obtain ⟨X,Y,h,e⟩ := tripleClaim k m (by omega) hm H
  let pad (Z : Fin 3 → LowerVec k) : Fin 5 → LowerVec k := Fin.cons 0 (Fin.cons 0 Z)
  refine ⟨pad X,pad Y,?_,?_⟩
  · intro j t
    unfold unitMass reports
    simp only [Fin.sum_univ_succ (n := 4),Fin.sum_univ_succ (n := 3),
      pad,Fin.cons_zero,Fin.cons_succ,add_right_inj]
    exact h j t
  · intro he
    apply e
    intro a b
    have z := he a b
    unfold equalSum unitMass at z
    simp only [Fin.sum_univ_succ (n := 4),Fin.sum_univ_succ (n := 3),
      pad,Fin.cons_zero,Fin.cons_succ,add_right_inj] at z
    exact z
end F20
