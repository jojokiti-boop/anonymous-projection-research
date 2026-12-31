import Endpoint
namespace F6
theorem ok : Rec [0,1,1,2] 2 2 := by
  intro r
  by_cases h1 : r = 0
  · subst r; decide +kernel
  by_cases h2 : r = 1
  · subst r; decide +kernel
  have h3 : 1 ≤ r := by omega
  have h4 : 2 ≤ r := by omega
  have h5 : 1 ≤ r + 2 := by omega
  have h6 : 2 ≤ r + 2 := by omega
  simp [h, U, h3, h4, h5, h6]
example : 2^2 < [0,1,1,2].length^2 := strict (by decide) (by decide) (by decide) ok
/- Removing the second seed permits equality: the saturated profile. -/
theorem saturated : Rec [0,2] 2 2 := by
  intro r
  have h2 : 2 ≤ r+2 := by omega
  by_cases h1 : 2 ≤ r <;> simp [h,U,h1,h2]
example : h [0,2] 1 = 1 ∧ [0,2].length^2 = 2^2 := by decide +kernel
example : ¬ Rec [0,1] 2 2 := fun h => (by decide +kernel : ¬ (2 * F6.h [0,1] 0 ≤ U [0,1] (0+2) + U [0,1] 0)) (h 0)
#print axioms beq
#print axioms balance
#print axioms blocks
#print axioms boosted
#print axioms compare_prefix
#print axioms quantitative
#print axioms strict
#print axioms excludes
#check quantitative
#check strict
#check excludes
end F6
