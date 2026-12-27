import Clouds

namespace Erasure
noncomputable section
open Polynomial Module Finset

variable {m d : ℕ} {K ι : Type*} [Field K]

def tuples (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) :
    Submodule K (ι → K[X]) where
  carrier := {p | feasible R s E q p}
  zero_mem' := by simp [feasible]
  add_mem' := by
    rintro u v ⟨hu,fu⟩ ⟨hv,fv⟩
    refine ⟨fun i => (natDegree_add_le _ _).trans (max_le (hu i) (hv i)),?_⟩
    intro a ha i j h
    simp [fu a ha i j h,fv a ha i j h]
  smul_mem' := by
    rintro c u ⟨hu,fu⟩
    refine ⟨fun i => (natDegree_smul_le _ _).trans (hu i),?_⟩
    intro a ha i j h
    simp [smul_eq_C_mul,fu a ha i j h]

def values (z : K) : (ι → K[X]) →ₗ[K] (ι → K) where
  toFun p := evaluate p z
  map_add' := by intros; ext; simp [evaluate]
  map_smul' := by intros; ext; simp [evaluate,smul_eq_C_mul]

theorem val_range (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (z : K) :
    LinearMap.range ((values z).comp (tuples R s E q).subtype) = space R s E q z := by
  ext f
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨p,p.property,rfl⟩
  · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩

variable [Fintype ι]

instance tuples_finite (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) :
    Module.Finite K (tuples R s E q) := by
  let e : tuples R s E q →ₗ[K] (ι → Fin (q+1) → K) := {
    toFun p i a := (p.val i).coeff a.val
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  apply Module.Finite.of_injective e
  intro p w h
  apply Subtype.ext
  ext i a
  by_cases l : a ≤ q
  · exact congrFun (congrFun h i) ⟨a,Nat.lt_succ_of_le l⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (p.property.1 i) (not_le.mp l)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w.property.1 i) (not_le.mp l))]

theorem dimensions (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (z : K)
    (hz : ∀ i, i ∈ E ↔ s i = z) :
    finrank K (space R s ∅ (q+1) z) + finrank K (tuples R s E q) =
      finrank K (tuples R s ∅ (q+1)) := by
  let f : tuples R s E q →ₗ[K] tuples R s ∅ (q+1) := {
    toFun p := ⟨fun i => (X-C z) * p.val i, by
      refine ⟨fun i => natDegree_mul_le.trans ?_,?_⟩
      · rw [natDegree_X_sub_C,add_comm]
        exact Nat.add_le_add_right (p.property.1 i) 1
      intro a _ i j h
      by_cases ha : a ∈ E
      · simp [(hz a).mp ha]
      simp [p.property.2 a ha i j h]⟩
    map_add' := by intros; apply Subtype.ext; funext i; simp [mul_add]
    map_smul' := by intros; apply Subtype.ext; funext i; simp }
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (X_sub_C_ne_zero z) (congrFun (congrArg Subtype.val h) i)
  let g := (values z).comp (tuples R s ∅ (q+1)).subtype
  have hfg : LinearMap.ker g = LinearMap.range f := by
    ext p
    constructor
    · intro h
      have hd (i : ι) : (X - C z) ∣ p.val i := dvd_iff_isRoot.mpr
        (congrFun (show g p = 0 from h) i)
      choose u hu using hd
      have fu : feasible R s E q u := by
        constructor
        · intro i
          by_cases t : u i = 0
          · simp [t]
          have b := p.property.1 i
          rw [hu i,natDegree_mul (X_sub_C_ne_zero z) t,natDegree_X_sub_C] at b
          omega
        intro a ha i j h
        have t := p.property.2 a (by simp) i j h
        rw [hu i,hu j,eval_mul,eval_mul,eval_sub,eval_X,eval_C] at t
        exact mul_left_cancel₀ (sub_ne_zero.mpr (mt (hz a).mpr ha)) t
      exact ⟨⟨u,fu⟩,Subtype.ext (funext fun i => (hu i).symm)⟩
    · rintro ⟨u,rfl⟩
      change g (f u) = 0
      ext i
      simp [g,f,values,evaluate]
  have h := g.finrank_range_add_finrank_ker
  rw [hfg,LinearMap.finrank_range_of_inj hf,show LinearMap.range g = _ from val_range R s ∅ (q+1) z] at h
  exact h

omit [Fintype ι] in
theorem zero_dim (R : Pattern m ι) (s : Fin m → K) (z : K) :
    finrank K (space R s ∅ 0 z) = finrank K (tuples R s ∅ 0) := by
  rw [←val_range]
  apply LinearMap.finrank_range_of_inj
  intro p u h
  apply Subtype.ext
  funext i
  have t : (p.val i).eval z = (u.val i).eval z := congrFun h i
  have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (p.property.1 i))
  have hu := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (u.property.1 i))
  rw [hp,hu,eval_C,eval_C] at t
  rw [hp,hu,t]


def heightAt (R : Pattern m ι) (s : Fin m → K) (z : K) (q : ℕ) :=
  finrank K (space R s ∅ q z)

def defect (R : Pattern m ι) (s : Fin m → K) (z : K) (q : ℕ) (a : Fin m) :=
  heightAt R s z q - heightAt R s (s a) q

theorem off_dim (R : Pattern m ι) (s : Fin m → K) (q : ℕ) (z : K)
    (hz : z ∉ Set.range s) :
    heightAt R s z (q+1) + finrank K (tuples R s ∅ q) = finrank K (tuples R s ∅ (q+1)) :=
  dimensions R s ∅ q z (fun i => iff_of_false (notMem_empty i) (fun e => hz ⟨i,e⟩))

theorem off_sum (R : Pattern m ι) (s : Fin m → K) (q : ℕ) (z : K)
    (hz : z ∉ Set.range s) :
    ∑ i ∈ range (q+1), heightAt R s z i = finrank K (tuples R s ∅ q) := by
  induction q with
  | zero => simpa [heightAt] using zero_dim R s z
  | succ q ih => rw [sum_range_succ,ih,add_comm,off_dim R s q z hz]

theorem off_eq (R : Pattern m ι) (s : Fin m → K) (q : ℕ) (z w : K)
    (hz : z ∉ Set.range s) (hw : w ∉ Set.range s) :
    heightAt R s z q = heightAt R s w q := by
  cases q with
  | zero => exact (zero_dim R s z).trans (zero_dim R s w).symm
  | succ q => exact Nat.add_right_cancel ((off_dim R s q z hz).trans (off_dim R s q w hw).symm)

omit [Fintype ι] in
theorem tuple_le (R : Pattern m ι) (s : Fin m → K) (q : ℕ) {E F : State m} (h : E ⊆ F) :
    tuples R s E q ≤ tuples R s F q :=
  fun _ u => ⟨u.1,fun a ha => u.2 a (fun e => ha (h e))⟩

theorem delta_eq (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (q : ℕ) (z : K) (hz : z ∉ Set.range s) (a : Fin m) :
    defect R s z (q+1) a + finrank K (tuples R s ∅ q) = finrank K (tuples R s {a} q) := by
  have h := off_dim R s q z hz
  have g : heightAt R s (s a) (q+1) + finrank K (tuples R s {a} q) =
      finrank K (tuples R s ∅ (q+1)) :=
    dimensions R s {a} q (s a) (by simp [inj.eq_iff])
  have l := Submodule.finrank_mono (tuple_le R s q (empty_subset ({a} : State m)))
  unfold defect
  omega

theorem added_rank (R : Pattern m ι) (s : Fin m → K)
    (q : ℕ) (a : Fin m) :
    finrank K (tuples R s ∅ q) + finrank K (space R s {a} q (s a)) ≤
    finrank K (tuples R s {a} q) + finrank K (space R s ∅ q (s a)) := by
  let f (E) := (values (s a)).comp (tuples R s E q).subtype
  let g : LinearMap.ker (f ∅) →ₗ[K] LinearMap.ker (f {a}) := {
    toFun p := ⟨⟨p.val.val,tuple_le R s q (empty_subset _) p.val.property⟩,p.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have gi : Function.Injective g := by
    intro u v h
    exact Subtype.ext (Subtype.ext (congrArg (fun t => t.val.val) h))
  have gg := LinearMap.finrank_le_finrank_of_injective gi
  rw [← val_range,← val_range,←(f ∅).finrank_range_add_finrank_ker,
    ←(f {a}).finrank_range_add_finrank_ker]
  dsimp [f] at *
  omega

def admissible (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) :
    Submodule K (ι → K[X]) where
  carrier := {p | p ∈ tuples R s E q ∧
    ∀ z ∉ Set.range s, values z p ∈ space R s ∅ (q+1) z}
  zero_mem' := by simp
  add_mem' := by
    rintro p u ⟨hp,gp⟩ ⟨hu,gu⟩
    refine ⟨Submodule.add_mem _ hp hu, fun z hz => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (gp z hz) (gu z hz)
  smul_mem' := by
    rintro c p ⟨hp,gp⟩
    refine ⟨Submodule.smul_mem _ _ hp, fun z hz => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ _ (gp z hz)

instance admissible_finite (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) :
    Module.Finite K (admissible R s E q) :=
  Module.Finite.of_injective (Submodule.inclusion
    (show admissible R s E q ≤ tuples R s E q from fun _ h => h.1))
    (Submodule.inclusion_injective _)

omit [Fintype ι] in
theorem single_adm (R : Pattern m ι) (s : Fin m → K) (E : State m) (q : ℕ) (a : Fin m)
    (ha : a ∈ E) : tuples R s {a} q ≤ admissible R s E q := by
  intro p hp
  refine ⟨tuple_le R s q (singleton_subset_iff.mpr ha) hp,fun z hz => ?_⟩
  have h : (z-s a) • values z p ∈ space R s ∅ (q+1) z := by
    refine ⟨fun i => (X-C (s a)) * p i,⟨fun i => natDegree_mul_le.trans ?_,?_⟩,?_⟩
    · rw [natDegree_X_sub_C,add_comm]
      exact Nat.add_le_add_right (hp.1 i) 1
    · intro b _ i j t
      by_cases e : b = a
      · simp [e]
      simp [hp.2 b (by simpa using e) i j t]
    ext; simp [evaluate,values]
  have ne : z - s a ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨a,h.symm⟩)
  simpa [smul_smul,ne] using (space R s ∅ (q+1) z).smul_mem (z - s a)⁻¹ h


theorem add_adm (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (q : ℕ) (z : K) (hz : z ∉ Set.range s) (E : State m) :
    ∑ a ∈ E, defect R s z (q+1) a + finrank K (tuples R s ∅ q) ≤
      finrank K (admissible R s E q) := by
  induction E using Finset.induction_on with
  | empty =>
    rw [sum_empty,zero_add]
    apply Submodule.finrank_mono
    intro p hp
    exact ⟨hp,fun _ _ => larger (Finset.Subset.refl _) (Nat.le_succ _) _ ⟨p,hp,rfl⟩⟩
  | @insert a E ha ih =>
    have l : admissible R s E q ⊔ tuples R s {a} q ≤ admissible R s (insert a E) q := by
      refine sup_le ?_ (single_adm R s _ q a (mem_insert_self _ _))
      exact fun _ h => ⟨tuple_le R s q (subset_insert a E) h.1,h.2⟩
    have g : admissible R s E q ⊓ tuples R s {a} q ≤ tuples R s ∅ q := by
      intro p hp
      refine ⟨hp.2.1,fun b _ i j h => ?_⟩
      by_cases e : b = a
      · subst b; exact hp.1.1.2 a ha i j h
      exact hp.2.2 b (by simpa using e) i j h
    have x := Submodule.finrank_mono l
    have y := Submodule.finrank_mono g
    have u := Submodule.finrank_sup_add_finrank_inf_eq (admissible R s E q) (tuples R s {a} q)
    have w := delta_eq R s inj q z hz a
    rw [sum_insert ha]
    omega

variable [Infinite K]

omit [Field K] in
theorem off_list (s : Fin m → K) (n : ℕ) :
    ∃ w : Fin n → K, Function.Injective w ∧ ∀ i, w i ∉ Set.range s := by
  let A := (Set.range s)ᶜ
  haveI : Infinite A := Set.infinite_coe_iff.mpr (Set.finite_range s).infinite_compl
  let e := Infinite.natEmbedding A
  exact ⟨fun i => (e i.val).val,fun _ _ g => Fin.ext (e.injective (Subtype.ext g)),
    fun i => (e i.val).property⟩

theorem adm_bound (R : Pattern m ι) (s : Fin m → K)
    (q : ℕ) (z : K) (hz : z ∉ Set.range s) (E : State m) :
    finrank K (admissible R s E q) ≤ (q+1) * heightAt R s z (q+1) := by
  obtain ⟨w,hi,hw⟩ := off_list s (q+1)
  let e : admissible R s E q →ₗ[K] ((i : Fin (q+1)) → space R s ∅ (q+1) (w i)) := {
    toFun p i := ⟨values (w i) p.val,p.property.2 _ (hw i)⟩
    map_add' := by intros; funext; apply Subtype.ext; simp
    map_smul' := by intros; funext; apply Subtype.ext; simp }
  have he : Function.Injective e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p h
    apply Subtype.ext
    funext i
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p.val i) hi
      (fun j => congrFun (congrArg Subtype.val (congrFun h j)) i)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (p.property.1.1 i))
  have h := LinearMap.finrank_le_finrank_of_injective he
  rw [finrank_pi_fintype] at h
  refine h.trans ?_
  change ∑ i, heightAt R s (w i) (q+1) ≤ _
  rw [sum_congr rfl (g := fun _ => heightAt R s z (q+1))
    (fun i _ => off_eq R s (q+1) (w i) z (hw i) hz)]
  simp

def budget (h : ℕ → ℕ) (q : ℕ) := q * h q - ∑ a ∈ range q, h a

theorem loss_budget (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (q : ℕ) (z : K) (hz : z ∉ Set.range s) :
    ∑ a, defect R s z q a ≤ budget (heightAt R s z) q := by
  cases q with
  | zero =>
    simp [defect,heightAt,zero_dim,budget]
  | succ q =>
    have h := (add_adm R s inj q z hz univ).trans (adm_bound R s q z hz univ)
    rw [← off_sum R s q z hz] at h
    unfold budget
    omega

theorem basic_gain (R : Pattern m ι) (s : Fin m → K)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d)
    (q : ℕ) (a : Fin m) :
    finrank K (space R s ∅ (q+d) (s a)) + finrank K (space R s ∅ q (s a)) ≤
      finrank K (space R s {a} (q+d) (s a)) := by
  obtain ⟨p,hp,sep⟩ := avoid_edges (R a) (space R s {a} d (s a)) (by
    intro u v r
    obtain ⟨p,hp,t⟩ := mob a u v r
    exact ⟨_,⟨p,hp,rfl⟩,t⟩)
  apply gain_full (R a) (cover a) _ _ _ (flat (notMem_empty _)) (flat (notMem_empty _))
    (larger (empty_subset _) le_rfl _) p sep
  intro t ht
  rw [add_comm]
  exact times hp (larger (empty_subset _) le_rfl _ ht)

theorem recurrence (R : Pattern m ι) (s : Fin m → K) (inj : Function.Injective s)
    (cover : ∀ a i, ∃ j, R a i j) (mob : Mobile R s d)
    (q : ℕ) (z : K) (hz : z ∉ Set.range s) :
    m * heightAt R s z q ≤
      budget (heightAt R s z) (q+(d+1)) + budget (heightAt R s z) q := by
  refine le_trans ?_ (Nat.add_le_add (loss_budget R s inj _ z hz) (loss_budget R s inj q z hz))
  have eq : m * heightAt R s z q = ∑ _a : Fin m, heightAt R s z q := by simp
  rw [←sum_add_distrib,eq]
  apply sum_le_sum
  intro a _
  have h := basic_gain R s cover mob q a
  have g := added_rank R s (q+d) a
  have l := delta_eq R s inj (q+d) z hz a
  rw [←Nat.add_assoc]
  have t : defect R s z q a = heightAt R s z q - finrank K (space R s ∅ q (s a)) := rfl
  omega

end
end Erasure

#print axioms Erasure.recurrence

