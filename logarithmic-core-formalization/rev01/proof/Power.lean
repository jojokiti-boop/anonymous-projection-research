import Std

/-! Convolution of two finite pivot profiles. All quantities are natural numbers.
No polynomial rings, analytic limits or independence assumptions are used here. -/
namespace F6

def h (b : List Nat) (r : Nat) := (b.filter (fun x => decide (x ≤ r))).length

def U (b : List Nat) (r : Nat) := (b.filter (fun x => decide (x ≤ r))).sum

def Rec (b : List Nat) (k D : Nat) : Prop :=
  ∀ r : Nat, D * h b r ≤ U b (r + k) + U b r

def conv (a b : List Nat) : List Nat :=
  a.flatMap fun x => b.map fun y => x+y

theorem conv_length (a b : List Nat) : (conv a b).length = a.length * b.length := by
  induction a with
  | nil => simp [conv]
  | cons x xs ih =>
    change (b.map (fun y => x+y) ++ conv xs b).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

private def tot (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + tot f xs

private theorem tot_add (f g : Nat → Nat) (a : List Nat) :
    tot (fun x => f x + g x) a = tot f a + tot g a := by
  induction a <;> simp [tot, *, Nat.add_assoc, Nat.add_left_comm]

private theorem tot_swap (f : Nat → Nat → Nat) (a b : List Nat) :
    tot (fun x => tot (f x) b) a = tot (fun y => tot (fun x => f x y) a) b := by
  induction a with
  | nil =>
    change 0 = tot (fun _ => 0) b
    induction b with
    | nil => rfl
    | cons y ys ih => simp only [tot, Nat.zero_add] ; exact ih
  | cons x xs ih =>
    simp only [tot, ih, tot_add]

private theorem tot_conv (f : Nat → Nat) (a b : List Nat) :
    tot f (conv a b) = tot (fun x => tot (fun y => f (x+y)) b) a := by
  have aux (x : Nat) (c l : List Nat) :
      tot f (c.map (fun y => x+y) ++ l) = tot (fun y => f (x+y)) c + tot f l := by
    induction c <;> simp [tot, *,Nat.add_assoc]
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change tot f (b.map (fun y => x+y) ++ conv xs b) = _
    rw [aux, ih]
    rfl

private def hit (r x y : Nat) := if x+y ≤ r then 1 else 0
private def fee (r x y : Nat) := if x+y ≤ r then y else 0

private theorem h_sum (a : List Nat) (r : Nat) :
    h a r = tot (fun y => if y ≤ r then 1 else 0) a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold h at *
    by_cases hx : x ≤ r <;> simp [hx, tot, ih, Nat.add_comm]

private theorem U_sum (a : List Nat) (r : Nat) :
    U a r = tot (fun y => if y ≤ r then y else 0) a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold U at *
    by_cases hx : x ≤ r <;> simp [hx, tot, ih]

private theorem hit_count (b : List Nat) (r x : Nat) (hx : x ≤ r) :
    tot (hit r x) b = h b (r-x) := by
  rw [h_sum]
  have eq : hit r x = (fun y => if y ≤ r-x then 1 else 0) := by
    funext y
    simp only [hit, show x+y ≤ r ↔ y ≤ r-x by omega]
  rw [eq]

private theorem fee_sum (b : List Nat) (r x : Nat) (hx : x ≤ r) :
    tot (fee r x) b = U b (r-x) := by
  rw [U_sum]
  have eq : fee r x = (fun y => if y ≤ r-x then y else 0) := by
    funext y
    simp only [fee, show x+y ≤ r ↔ y ≤ r-x by omega]
  rw [eq]

/-- One factor contributes its own degree at every pair. -/
private def charge (a b : List Nat) (r : Nat) :=
  tot (fun x => tot (fee r x) b) a

private theorem conv_count (a b : List Nat) (r : Nat) :
    h (conv a b) r = tot (fun x => tot (hit r x) b) a := by
  rw [h_sum, tot_conv]
  rfl

theorem conv_h_symm (a b : List Nat) (r : Nat) :
    h (conv a b) r = h (conv b a) r := by
  rw [conv_count, conv_count, tot_swap (hit r) a b]
  have eq : (fun y => tot (fun x => hit r x y) a) = (fun y => tot (hit r y) a) := by
    funext y
    exact congrArg (fun f => tot f a) (funext (fun x => by simp [hit,Nat.add_comm]))
  rw [eq]

private theorem conv_cost (a b : List Nat) (r : Nat) :
    U (conv a b) r = charge b a r + charge a b r := by
  have eq (x y : Nat) : (if x+y ≤ r then x+y else 0) = fee r y x + fee r x y := by
    by_cases hx : x+y ≤ r <;> simp [fee,hx,Nat.add_comm y x]
  rw [U_sum,tot_conv]
  unfold charge
  rw [tot_swap (fee r) b a]
  simp only [eq, tot_add]

private theorem slice_bound {b : List Nat} {k D : Nat} (hr : Rec b k D) (r x : Nat) :
    D * tot (hit r x) b ≤ tot (fee (r+k) x) b + tot (fee r x) b := by
  by_cases hx : x ≤ r
  · rw [hit_count b r x hx, fee_sum b (r+k) x (by omega), fee_sum b r x hx,
      show r+k-x = (r-x)+k by omega]
    exact hr (r-x)
  · have hz : tot (hit r x) b = 0 := by
      clear hr
      induction b with
      | nil => rfl
      | cons y ys ih =>
        simp only [tot, hit, if_neg (show ¬ x+y ≤ r by omega), Nat.zero_add]
        exact ih
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _

private theorem charge_bound {b : List Nat} {k D : Nat} (hr : Rec b k D)
    (a : List Nat) (r : Nat) :
    D * h (conv a b) r ≤ charge a b (r+k) + charge a b r := by
  rw [conv_count]
  unfold charge
  induction a with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot, Nat.mul_add]
    have hs := slice_bound hr r x
    omega

/-- Degree profiles combine by ordinary additive convolution, with multiplicities. -/
theorem conv_rec {a b : List Nat} {k D E : Nat} (ha : Rec a k D) (hb : Rec b k E) :
    Rec (conv a b) k (D+E) := by
  intro r
  have h1 := charge_bound ha b r
  rw [conv_h_symm] at h1
  have h2 := charge_bound hb a r
  rw [Nat.add_mul, conv_cost, conv_cost]
  omega

/-- A zero-degree element in the first factor preserves all ranks of the second. -/
theorem conv_h_ge {a : List Nat} (ha : 1 ≤ h a 0) (b : List Nat) (r : Nat) :
    h b r ≤ h (conv a b) r := by
  rw [conv_count]
  induction a with
  | nil => simp [h] at ha
  | cons x xs ih =>
    simp only [tot]
    by_cases hx : x = 0
    · subst x
      rw [hit_count b r 0 (Nat.zero_le _), Nat.sub_zero]
      exact Nat.le_add_right _ _
    · have ha' : 1 ≤ h xs 0 := by
        simpa [h, hx] using ha
      exact Nat.le_trans (ih ha') (Nat.le_add_left _ _)

def profilePow (b : List Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => conv (profilePow b n) b

theorem profilePow_spec {b : List Nat} {k D : Nat} (h0 : 1 ≤ h b 0)
    (hr : Rec b k D) (n : Nat) :
    (profilePow b n).length = b.length ^ n ∧ 1 ≤ h (profilePow b n) 0 ∧
    Rec (profilePow b n) k (D * n) := by
  induction n with
  | zero =>
    refine ⟨by simp [profilePow], by simp [profilePow, h], ?_⟩
    intro r
    simp
  | succ n ih =>
    obtain ⟨hlen, hz, hc⟩ := ih
    rw [profilePow, conv_length, hlen, Nat.pow_succ, Nat.mul_succ]
    exact ⟨rfl, Nat.le_trans h0 (conv_h_ge hz b 0), conv_rec hc hr⟩

theorem power {b : List Nat} {k D : Nat} (hk : 0 < k) (h0 : 1 ≤ h b 0)
    (hd : 2 ≤ h b (k-1)) (hr : Rec b k D) :
    ∃ p : List Nat, p.length = b.length ^ k ∧ 1 ≤ h p 0 ∧ 2 ≤ h p (k-1) ∧ Rec p k (D * k) := by
  obtain ⟨hlen, hz, hc⟩ := profilePow_spec h0 hr k
  refine ⟨profilePow b k, hlen, hz, ?_, hc⟩
  have hprev := (profilePow_spec h0 hr (k-1)).2.1
  have ht := Nat.le_trans hd (conv_h_ge hprev b (k-1))
  rw [← profilePow, show (k-1).succ = k by omega] at ht
  exact ht
end F6
