import Real23Target
import Differential23
import Solver23
import Extend23
open Module LinearMap F18 F22
open scoped Classical
noncomputable section
namespace F23

variable {I V E W : Type} [Fintype E]

theorem residual23 (C : I → RMap E W) (c : fixed23 ℚ C)
    (H : I → V → ℝ) (A : RMap V E) (ha : ∀ i, C i (A (H i)) = 0)
    (U : I → V → ℝ) (Y : RMap V E) (hy : ∀ i, C i (Y (H i) + A (U i)) = 0)
    (d : Derivation ℚ ℝ ℝ) (hd : ∀ i j, d (H i j) = U i j) :
    (Y - derivMap23 d A) ∈ ker (incidence C H) := by
  apply mem_ker.mpr
  funext i
  have eq := incidenceDiff23 C c H A ha d i
  rw [funext (hd i), map_add] at eq
  have eq' := hy i
  rw [map_add] at eq'
  change C i (Y (H i) - derivMap23 d A (H i)) = 0
  rw [map_sub, sub_eq_zero]
  exact add_right_cancel (eq'.trans eq.symm)

theorem realClaim : RealClaim := by
  intro I V E W _ _ _ C c H hi
  obtain ⟨J, jt, p, b, hp⟩ := solverClaim C H
  refine ⟨J,jt,p,b,hp,extendClaim _ hi,?_⟩
  intro t it U Y hy
  let A := (b.symm t).val
  have ha (i) : C i (A (H i)) = 0 := congrFun (mem_ker.mp (b.symm t).property) i
  let y (j : J) := Y (Pi.single (p j).1 1) (p j).2
  obtain ⟨d,hd⟩ := prescribeClaim _ (algebraic23 _ it)
    (Sum.elim (Function.uncurry U) y)
  have hu (i j) : d (H i j) = U i j := hd (Sum.inl (i,j))
  have hdA : Y - derivMap23 d A = 0 := by
    let X : ker (incidence C H) := ⟨_,residual23 C c H A ha U Y hy d hu⟩
    have ex : X = 0 := by
      apply b.injective
      rw [map_zero]
      funext j
      rw [hp]
      change Y (Pi.single (p j).1 1) (p j).2 -
        derivMap23 d A (Pi.single (p j).1 1) (p j).2 = (0 : ℝ)
      rw [derivMap23_entry, sub_eq_zero]
      have et : A (Pi.single (p j).1 1) (p j).2 = t j :=
        (hp (b.symm t) j).symm.trans (congrFun (b.apply_symm_apply t) j)
      rw [et]
      exact (hd (Sum.inr j)).symm
    exact congrArg Subtype.val ex
  refine ⟨d, hu, fun v => ?_⟩
  rw [sub_eq_zero.mp hdA]
  exact (sub_add_cancel _ _).symm

theorem redundantClaim : RedundantClaim := by
  intro I V E W _ _ _ C c H G hg gen t it A a ha U Y hy
  obtain ⟨d,hd⟩ := prescribeClaim _ (algebraic23 _ it)
    (Sum.elim (Function.uncurry U) 0)
  have hu (i j) : d (H i j) = U i j := hd (Sum.inl (i,j))
  let X := Y - derivMap23 d A
  have kx := residual23 C c H A ha U Y hy d hu
  obtain ⟨u,he⟩ := gen X (fun i => congrFun (mem_ker.mp kx) i)
  obtain ⟨f,hf,df⟩ := freeClaim G hg _ t it u
  refine ⟨d+f,fun i j => ?_, fun v => ?_⟩
  · change d (H i j) + f (H i j) = _
    rw [hu, show f (H i j) = 0 from hf (i,j), add_zero]
  have hY : derivMap23 (d+f) A = Y := by
    have col (w : V) : derivMap23 (d+f) A (Pi.single w 1) = Y (Pi.single w 1) := by
      funext e
      rw [derivMap23_entry]
      change d (A (Pi.single w 1) e) + f (A (Pi.single w 1) e) = _
      have eq : f (A (Pi.single w 1) e) = X (Pi.single w 1) e := by
        rw [a,he]
        exact df (w,e)
      rw [eq, ← derivMap23_entry]
      exact add_sub_cancel _ _
    apply LinearMap.ext
    intro w
    rw [← sum23 w, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, col]
  rw [← hY]
  exact (sub_add_cancel _ _).symm
end F23
