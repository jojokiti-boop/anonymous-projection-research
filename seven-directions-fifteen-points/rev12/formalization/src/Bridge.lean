import Challenge
import Arbitrary
namespace Challenge
theorem main15 : Main := by
  intro rows
  obtain ⟨u,v,a,b,c,d⟩ := Fano.all_rows (fun i => (rows i).1) (fun i => (rows i).2)
  exact ⟨u,v,a,b,c,fun i => (maps _ _ _).mpr (d i)⟩
theorem padded : Padded := by
  intro r rows
  obtain ⟨u,v,a,b,c,d⟩ := Fano.padded (fun i => (rows i).1) (fun i => (rows i).2) r
  exact ⟨u,v,a,b,c,fun i => (maps _ _ _).mpr (d i)⟩
theorem sixteen : Sixteen := padded 1
theorem common : Common := extend main15
theorem sorted15 (rows : Fin 7 → Plane) :
    ∃ u v : Multiset Plane, u.card = 15 ∧ v.card = 15 ∧ u ≠ v ∧
    ∀ i, (u.map (readRow (rows i))).sort (· ≤ ·) = (v.map (readRow (rows i))).sort (· ≤ ·) := by
  obtain ⟨u,v,a,b,c,d⟩ := main15 rows
  exact ⟨u,v,a,b,c,fun i => (sorted _ _ _).mp (d i)⟩
theorem certificate : Main ∧ Padded ∧ Sixteen ∧ Common :=
  ⟨main15,padded,sixteen,common⟩
end Challenge
#print Challenge.Target
#print Challenge.Same
#print Challenge.readRow
#print Challenge.main15
#print Challenge.padded
#check Fano.all_rows
#check Fano.padded
#print axioms Fano.all_rows
#print axioms Fano.padded
#print axioms Challenge.certificate
#print axioms Challenge.sorted15
