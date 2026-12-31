import Pivot25Target
import FifthRoots25
open Module MvPolynomial
noncomputable section
namespace F25

theorem pivotDegreeClaim : PivotDegreeClaim := by
  intro R I J _ _ _ M x s linear sparse
  -- Transposition indexes the factors by rows in the Leibniz expansion.
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  refine (degreeOf_sum_le x _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (degreeOf_mul_le x _ _).trans ?_
  rw [← map_intCast (C : R →+* MvPolynomial I R), degreeOf_C, zero_add]
  refine (degreeOf_prod_le x _ _).trans ?_
  simp only [Matrix.transpose_apply]
  have eq : ∑ i ∈ s, (M i (σ i)).degreeOf x = ∑ i, (M i (σ i)).degreeOf x :=
    Finset.sum_subset (Finset.subset_univ s) (fun i _ h => sparse i h (σ i))
  rw [← eq]
  calc
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum (fun i _ => linear i (σ i))
    _ = _ := by simp

theorem pivotClaim : PivotClaim := by
  intro K _ _ _ cop I J _ _ _ M linear sparse
  have deg (x) : M.det.degreeOf x ≤ 4 := by
    obtain ⟨s,size,out⟩ := sparse x
    exact (pivotDegreeClaim M x s (linear x) out).trans size
  refine ⟨deg,?_⟩
  intro nz p hp inj L _ _ a ha
  have survive := fifthRootsClaim cop p hp inj a ha M.det nz deg
  rw [AlgHom.map_det] at survive
  exact survive

end F25
