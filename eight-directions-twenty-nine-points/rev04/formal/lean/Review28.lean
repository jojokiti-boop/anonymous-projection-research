import FanoOrdinaryPadding
import Fixed26

/- Project adapter for the 28-point case. It derives F8 from the published theorem. -/
noncomputable section
namespace Review28
open EightD24 Eight25 Eight26

theorem coords (d : Row) :
    (fun p : Point => d (1,0)*p.1 + d (0,1)*p.2) = (fun p : Point => d p) := by
  funext p
  have split : p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point) = p := by
    ext <;> simp
  calc
    _ = d (p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point)) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [mul_comm (d (1,0)), mul_comm (d (0,1))]
    _ = d p := congrArg d split

theorem fromPublic : EightD24.F8 := by
  intro D
  obtain ⟨U,V,u,v,ne,eq⟩ := Fano.all_rows_finset (fun i => D i (1,0)) (fun i => D i (0,1))
  refine ⟨U,V,u,v,ne,fun i => ?_⟩
  have e := eq i
  change U.val.map (fun p => D i (1,0)*p.1 + D i (0,1)*p.2) =
         V.val.map (fun p => D i (1,0)*p.1 + D i (0,1)*p.2) at e
  rw [coords (D i)] at e
  exact e

theorem lower (n : ℕ) (h : 15 ≤ n) : ¬ Sufficient 7 n :=
  seven_or_fewer fromPublic h (le_refl 7)

theorem gated (h : ReducedTest (proposed 28) 28) :
    Eight24.SeparatesThrough (proposed 28) 28 :=
  (core_iff 28 (by decide)).mp h

theorem intervalIf (h : ReducedTest (proposed 28) 28)
    (n : ℕ) (lo : 15 ≤ n) (hi : n ≤ 28) : LeastRows 8 n :=
  Eight26.interval 28 (by decide) h fromPublic lo hi

#print Eight25.ReducedTest
#print Eight24.SeparatesThrough
#check Fano.all_rows_finset
#check Eight26.core_iff
#check Review28.fromPublic
#check Review28.gated
#check Review28.intervalIf
#print axioms coords
#print axioms fromPublic
#print axioms lower
#print axioms gated
#print axioms intervalIf
end Review28
