import Restart
open F6.Restart
#check variable_base
#check ladder
#print axioms prefix_min
#print axioms cont
#print axioms restart_deriv
#print axioms variable_base
#print axioms ladder

-- Exact planar 24-label comparison at a = 1/7. Clear all denominators.
example : 24^2 * 25^9 * 49^2 < 57^2 * 49^9 := by decide
example : ¬ (24^2 * 25^9 * 7^2 < 8^2 * 49^9) := by decide
