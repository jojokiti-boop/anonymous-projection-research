import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
def one (x y : Nat) : Bool :=
 let z := x &&& y
 z != 0 && (z &&& (z-1)) == 0
def good (l : List Nat) := l.all fun i => l.all fun j => i == j || one i j
theorem common : good [412107265, 1113596929, 621287425, 4366549058, 2298552450, 8632013058, 2686599204, 17214736516, 4580214020, 8859164712, 3229648968, 17249141512, 5369827376, 17314743376, 9131033232] && good [610288129, 419963905, 1116739585, 2290237506, 8627953794, 4378923266, 4564729892, 2701166724, 17215653124, 3223396392, 17247766600, 8866792200, 9127465008, 5372937296, 17315201680] = true := by decide
theorem isolate (a b c h k l : ℝ) (ab : a ≠ b) (ac : a ≠ c)
 (s : h+k+l=0) (y : a*h+b*k+c*l=0) (x : b*c*h+a*c*k+a*b*l=0) : h=0 := by
 have q : ((a-b)*(a-c))*h=0 := by
   linear_combination x + a*y - a*(b+c)*s
 exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac))
theorem separate (d e f g : ℝ) (a : d ≠ g) (b : e ≠ f) :
 d*e+f*g ≠ d*f+e*g := by
 intro h
 apply mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)
 linear_combination h
theorem asSet {α : Type} [DecidableEq α] (u : Multiset α) (hu : u.Nodup)
 (n : u.card = 15) : u.toFinset.card = 15 ∧ u.toFinset.val = u := by
 simp [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hu, Finset.card, n]
#print axioms common
#print axioms isolate
#print axioms separate
#print axioms asSet
def obs (a b c : ℝ) (u : ℝ × ℝ × ℝ) :=
 (u.1+u.2.1+u.2.2,a*u.1+b*u.2.1+c*u.2.2,b*c*u.1+a*c*u.2.1+a*b*u.2.2)
theorem recover (a b c : ℝ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
 Function.Injective (obs a b c) := by
 rintro ⟨h,k,l⟩ ⟨r,s,t⟩ e
 simp only [obs, Prod.mk.injEq] at e
 obtain ⟨u,v,w⟩ := e
 have I : h-r=0 := isolate a b c _ (k-s) (l-t) ab ac (by linear_combination u) (by linear_combination v) (by linear_combination w)
 have J : k-s=0 := isolate b a c _ (h-r) (l-t) ab.symm bc (by linear_combination u) (by linear_combination v) (by linear_combination w)
 have K : l-t=0 := by linear_combination u - I - J
 rw [sub_eq_zero.mp I, sub_eq_zero.mp J, sub_eq_zero.mp K]
#print axioms recover
