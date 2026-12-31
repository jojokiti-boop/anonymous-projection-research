import FanoRow0
import FanoRow1
import FanoRow2
import FanoRow3
import FanoRow4
import FanoRow5
import FanoRow6
import FanoOrder
namespace Fano
theorem fifteen (s : Fin 7 → ℝ) (h : StrictMono s) :
    ∃ U V : Multiset (ℝ × ℝ), U.card = 15 ∧ V.card = 15 ∧ U ≠ V ∧
      ∀ i : Fin 7, U.map (fun p => p.1 + s i * p.2) = V.map (fun p => p.1 + s i * p.2) := by
  refine ⟨left s, right s, left_size s, right_size s, distinct s h, ?_⟩
  intro i
  fin_cases i
  · exact row0 s
  · exact row1 s
  · exact row2 s
  · exact row3 s
  · exact row4 s
  · exact row5 s
  · exact row6 s
end Fano
#check @Fano.fifteen
#print axioms Fano.fifteen
