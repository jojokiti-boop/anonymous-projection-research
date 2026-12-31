import ReportsTarget
open Module LinearMap F18
noncomputable section
namespace F19

private theorem groupTag (s : Fin 5 → Labels) (p : Tag) (w : Fin 5 → ℝ)
    (v : Values) (t : ℝ) (hv : ∀ l, v l = v (p l)) :
    (∑ i, if v (s i) = t then w i else 0) =
      ∑ l, if v l = t then (∑ i, if p (s i) = l then w i else 0) else 0 := by
  let f (l : Labels) (i : Fin 5) : ℝ :=
    if p (s i) = l then (if v l = t then w i else 0) else 0
  calc
    _ = ∑ i, ∑ l, f l i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv (s i)]
      exact (Fintype.sum_ite_eq (p (s i)) (fun l => if v l = t then w i else 0)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      by_cases e : v l = t <;> simp [f,e]

private theorem tagOf (v : Values) (w : Masses 5)
    (h : ∀ t, (∑ i, if v (.inl i) = t then w.1 i else 0) =
              (∑ i, if v (.inr i) = t then w.2 i else 0)) :
    ∃ p : Tag, budget w p ∧ encoder p v = 0 := by
  let p := fun l => Function.invFun v (v l)
  have rep (l) : v (p l) = v l := Function.invFun_eq ⟨l,rfl⟩
  refine ⟨p,?_,?_⟩
  · intro l
    by_cases e : ∃ j, p j = l
    · obtain ⟨j,rfl⟩ := e
      have rule (i) : p i = p j ↔ v i = v j :=
        ⟨fun eq => (rep i).symm.trans ((congrArg v eq).trans (rep j)),
         fun eq => congrArg (Function.invFun v) eq⟩
      simp only [rule]
      exact h (v j)
    · push Not at e
      simp [e]
  · funext l
    exact sub_eq_zero.mpr (rep l).symm

private theorem reading {k m} (H : Fin m → Fin k → ℝ)
    (A : (Fin k → ℝ) →ₗ[ℝ] Values) (s : Fin 5 → Labels) (j : Fin m) (i : Fin 5) :
    reports H (sites A s) j i = A (H j) (s i) := by
  have ex : (∑ a, H j a • (Pi.single a 1 : Fin k → ℝ)) = H j := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply,mul_ite]
  conv_rhs => rw [← ex]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

private def pairMap {k} (X Y : Fin 5 → Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] Values where
  toFun h l := ∑ a, h a * (Sum.elim X Y l) a
  map_add' := by intros; funext l; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; funext l; simp [mul_assoc,Finset.mul_sum]

theorem reportsClaim : ReportsClaim := by
  classical
  intro D
  obtain ⟨T,hT,test⟩ := menuClaim 5 D
  refine ⟨T,hT,?_⟩
  intro k m H
  constructor
  · intro all w hw p hp A ha
    apply all _ _ w (hT hw)
    intro j t
    simp only [reading]
    have eq (l) : A (H j) l = A (H j) (p j l) :=
      sub_eq_zero.mp (congrFun (congrFun (mem_ker.mp ha) j) l)
    rw [groupTag Sum.inl (p j) w.1 (A (H j)) t eq,
        groupTag Sum.inr (p j) w.2 (A (H j)) t eq]
    apply Finset.sum_congr rfl
    intro l _
    split
    · exact hp j l
    · rfl
  · intro all X Y w hw ha a b
    apply (test m (reports H X) (reports H Y) (fun i => X i a * X i b)
      (fun i => Y i a * Y i b)).mpr _ w hw ha
    intro z hz agreeZ
    let A := pairMap X Y
    choose p hp he using fun j => tagOf (A (H j)) z (agreeZ j)
    have ans := all z hz p hp A (mem_ker.mpr (funext he))
    have sx : sites A Sum.inl = X := by
      funext i c
      simp [sites,A,pairMap,Pi.single_apply,ite_mul]
    have sy : sites A Sum.inr = Y := by
      funext i c
      simp [sites,A,pairMap,Pi.single_apply,ite_mul]
    rw [sx,sy] at ans
    exact ans a b

theorem paddedClaim : PaddedClaim := by
  obtain ⟨T,hT,h⟩ := reportsClaim (nonnegative 5)
  exact ⟨T,hT,fun k H => h k (2*k) H⟩
end F19
