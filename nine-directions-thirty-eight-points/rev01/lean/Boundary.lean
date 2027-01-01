import Std

namespace D38

-- Numerators after clearing positive denominators of U and D.
def h (n : Int) := 9*(n-9)
def t (r s : Int) := 9*r-2*s
def e (n r s : Int) := r*h n-t r s*t r s
def u (n r s : Int) :=
  (r*h n-(n-9)*t r s)*(r*h n+9*t r s)-n*e n r s*h n
def disc (n r s : Int) :=
  u n r s * u n r s - n*n*n*t r s*t r s*e n r s*h n

def exclude (n r s : Int) : Bool :=
  decide (0 < u n r s ∧ 0 < disc n r s)

theorem crossover : 0 < disc 37 11 24 ∧ disc 38 11 24 < 0 ∧
    0 < u 37 11 24 ∧ 0 < u 38 11 24 ∧ disc 38 10 21 < 0 := by decide +kernel

theorem scalar : exclude 38 10 20 && exclude 38 11 23 &&
    exclude 38 12 27 && exclude 38 13 30 := by decide +kernel

-- If any layer cubics survive, all points outside their support are essential.
theorem essential (d q p t' : Nat)
    (hd : 4 ≤ d) (hs : 1 ≤ t') (hp : p ≤ q)
    (hspan : d+p ≤ t'+q) (hsign : 2*t'+2 ≤ p)
    (hcost : 6*q ≤ 38+2*p) :
    d = 4 ∧ d+p = t'+q ∧ 40+4*p ≤ 8*q := by omega

theorem six (d q : Nat) (hd : 4 ≤ d) (hs : d+2 ≤ q)
    (hm : 6*q ≤ 38) : d = 4 ∧ q = 6 := by omega

theorem sixCosts (a b c d' f g : Nat)
    (lo : 6 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d')
    (df : d' ≤ f) (fg : f ≤ g) (hm : a+b+c+d'+f+g = 38) :
    a=6 ∧ b=6 ∧ c=6 ∧ d'=6 ∧ ((f=6 ∧ g=8) ∨ (f=7 ∧ g=7)) := by omega

def load : Nat → Nat
  | 5 => 10 | 6 => 13 | 7 => 16 | 8 => 20 | 9 => 22 | 10 => 25 | _ => 0

theorem pencil (d : Nat) (hd : d ≤ 5) : load (5+d) < 17+2*d := by
  unfold load
  split <;> omega

#print axioms crossover
#print axioms scalar
#print axioms essential
#print axioms six
#print axioms sixCosts
#print axioms pencil
end D38
