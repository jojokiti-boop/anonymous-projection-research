import Power
namespace F6
def ps (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ps f n + f n

def B : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, j+1 => B d (j+1) + B d j

theorem bfull (d j : Nat) (hj : d ≤ j) : B d j = 2^d := by
  induction d generalizing j with
  | zero => simp [B]
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j => rw [B, ih _ (by omega), ih _ (by omega), Nat.pow_succ, Nat.mul_two]

theorem psB (d j : Nat) : ps (B (d+1)) (j+1) = ps (B d) (j+1) + ps (B d) j := by
  induction j with
  | zero => cases d <;> simp [B, ps]
  | succ j ih =>
    rw [ps, ih, B]
    simp only [ps]
    omega

theorem psOne (j : Nat) : ps (B 0) j = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ps, ih, B]

theorem bOne (d : Nat) : B d 1 = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [B, ih]
    cases d <;> simp [B]

theorem bZero (d : Nat) : B d 0 = 1 := by cases d <;> rfl

theorem beq (d j : Nat) :
  (j+1)*B d (j+1) + j*B d j = d*B d j + ps (B d) (j+1) + ps (B d) j := by
  induction d generalizing j with
  | zero => rw [psOne, psOne]; simp [B]
  | succ d ih =>
    cases j with
    | zero => simp [ps, bZero, bOne]
    | succ j =>
      have h1 := ih j
      have h2 := ih (j+1)
      rw [psB, psB, B, B]
      grind

theorem h_mono (p : List Nat) {a b : Nat} (hab : a ≤ b) : h p a ≤ h p b := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold h at *
    by_cases h1 : x ≤ a
    · simp [h1, Nat.le_trans h1 hab, ih]
    · by_cases h2 : x ≤ b <;> simp [h1, h2, ih] <;> omega

theorem balance (p : List Nat) (r : Nat) :
    U p r + ps (h p) r = r * h p r := by
  have step (t : Nat) : U p (t+1) + (t+1) * h p t = U p t + (t+1)*h p (t+1) := by
    induction p with
    | nil => simp [h, U]
    | cons x xs ih =>
      unfold U h at *
      by_cases hx : x ≤ t
      · simp [hx, show x ≤ t+1 by omega, Nat.mul_succ]
        omega
      · by_cases hy : x = t+1
        · subst x; simp [Nat.mul_succ]; omega
        · simp [hx, show ¬ x ≤ t+1 by omega, ih]
  induction r with
  | zero =>
    simp [ps]
    clear step
    induction p with
    | nil => rfl
    | cons x xs ih =>
      unfold U at *
      simp at ih
      by_cases hx : x = 0 <;> simp [hx, ih]
  | succ r ih =>
    have hs := step r
    rw [ps]
    simp only [Nat.succ_mul] at hs ⊢
    omega

/-- The initial level is deliberately clipped to one. -/
def H (p : List Nat) (k : Nat) (j : Nat) := if j = 0 then 1 else h p (j*k)

theorem block (f : Nat → Nat) (a b x : Nat) (hf : ∀ j, a ≤ j → x ≤ f j) :
    ps f a + b*x ≤ ps f (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hj := hf (a+b) (by omega)
    rw [Nat.add_succ a b, ps, Nat.succ_mul]
    omega

theorem blocks {p : List Nat} {k : Nat} (hk : 0 < k) (h0 : 1 ≤ h p 0)
    (hd : 2 ≤ h p (k-1)) (j : Nat) :
    k * ps (H p k) (j+1) < ps (h p) ((j+1)*k) := by
  induction j with
  | zero =>
    have hb := block (h p) 0 (k-1) 1 (fun _ ha => Nat.le_trans h0 (h_mono p ha))
    simp [ps] at hb
    simp [H,ps]
    conv => rhs; arg 2; rw [show k = (k-1)+1 by omega]
    rw [ps]; omega
  | succ j ih =>
    have hb := block (h p) ((j+1)*k) k (h p ((j+1)*k)) (fun _ ha => h_mono p ha)
    rw [ps, Nat.mul_add, Nat.succ_mul (j+1) k]
    simp only [H, Nat.succ_ne_zero, if_false] at *
    omega

theorem cost {p : List Nat} {k : Nat} (hk : 0 < k) (h0 : 1 ≤ h p 0)
    (hd : 2 ≤ h p (k-1)) (j : Nat) :
    U p (j*k) + k * ps (H p k) j ≤ k * (j * H p k j) ∧
    (0 < j → U p (j*k) + k * ps (H p k) j < k * (j * H p k j)) := by
  have hb := balance p (j*k)
  cases j with
  | zero => simp [ps] at hb ⊢; exact hb
  | succ j =>
    have ht := blocks hk h0 hd j
    have e : k * ((j+1) * H p k (j+1)) = ((j+1)*k) * h p ((j+1)*k) := by
      simp [H,Nat.mul_comm,Nat.mul_assoc]
    rw [e]
    omega


def Boost (F : Nat → Nat) (d : Nat) : Prop :=
  ∀ j, j < d → (d-j)*F j + ps F (j+1) + ps F j + 1 ≤ (j+1)*F (j+1)

theorem boosted {p : List Nat} {k d : Nat} (hk : 0 < k) (h0 : 1 ≤ h p 0)
    (hd : 2 ≤ h p (k-1)) (hr : Rec p k (d*k)) : Boost (H p k) d := by
  intro j hj
  have hs : H p k j ≤ h p (j*k) := by
    by_cases hz : j = 0
    · simpa [H,hz]
    · simp [H,hz]
  have h1 := Nat.le_trans (Nat.mul_le_mul_left _ hs) (hr (j*k))
  rw [←Nat.succ_mul] at h1
  have h2 := (cost hk h0 hd j).1
  have h3 := (cost hk h0 hd (j+1)).2 (by omega)
  have he : d*k * H p k j = k*((d-j)*H p k j) + k*(j*H p k j) := by
    rw [←Nat.mul_add, ←Nat.add_mul, Nat.sub_add_cancel (by omega)]
    ac_rfl
  rw [he] at h1
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [Nat.mul_add, Nat.mul_add]
  rw [Nat.succ_eq_add_one] at h1
  omega

theorem prefix_bound {d : Nat} {F : Nat → Nat} (r : Nat)
    (ih : ∀ j, j < r → (d+1)*B d j ≤ d*F j + 1) :
    (d+1)*ps (B d) r ≤ d*ps F r + r := by
  induction r with
  | zero => simp [ps]
  | succ r step =>
    have h1 := step (fun j hj => ih j (by omega))
    have h2 := ih r (by omega)
    rw [ps, ps, Nat.mul_add, Nat.mul_add d]
    omega

/-- Integer gain persists, even if the first block has only one unit of slack. -/
theorem compare_prefix {d : Nat} {F : Nat → Nat} (h0 : F 0 = 1)
    (hb : Boost F d) (r : Nat) (hr : r ≤ d) :
    (d+1)*B d r ≤ d*F r + 1 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp [h0, bZero]
    | succ j =>
      have h1 := prefix_bound (d:=d) (F:=F) (j+1) (fun i hi => ih i hi (by omega))
      have h2 := prefix_bound (d:=d) (F:=F) j (fun i hi => ih i (by omega) (by omega))
      have h3 := Nat.mul_le_mul_left (d-j) (ih j (by omega) (by omega))
      have h4 := Nat.mul_le_mul_left d (hb j hr)
      have he : (j+1)*B d (j+1) = (d-j)*B d j + ps (B d) (j+1) + ps (B d) j := by
        have heq := beq d j
        have hf : d*B d j = (d-j)*B d j + j*B d j := by
          rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      apply Nat.le_of_mul_le_mul_left (c := j+1) _ (by omega)
      rw [Nat.mul_left_comm _ (d+1), he, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm (d+1) (d-j), Nat.mul_add (j+1), Nat.mul_one,
        Nat.mul_left_comm (j+1) d]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (d-j) d] at h3
      simp only [Nat.mul_add, Nat.mul_one] at h4
      omega

theorem quantitative {b : List Nat} {k D : Nat} (hk : 0 < k) (h0 : 1 ≤ h b 0)
    (hd : 2 ≤ h b (k-1)) (hr : Rec b k D) :
    (D+1) * 2^D ≤ D * b.length^k + 1 := by
  obtain ⟨p, hlen, hp0, hpd, hpr⟩ := power hk h0 hd hr
  have hc := compare_prefix (F:=H p k) (by simp [H]) (boosted hk hp0 hpd hpr) D (Nat.le_refl D)
  rw [bfull D D (Nat.le_refl D)] at hc
  have hlim : H p k D ≤ p.length := by
    have hh (x : Nat) : h p x ≤ p.length := List.length_filter_le _ _
    by_cases hz : D = 0
    · simpa [H, hz] using Nat.le_trans hp0 (hh 0)
    · simpa [H,hz] using hh (D*k)
  rw [hlen] at hlim
  exact Nat.le_trans hc (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlim) _)

/-- Strict uniform incidence bound, including D=0. -/
theorem strict {b : List Nat} {k D : Nat} (hk : 0 < k) (h0 : 1 ≤ h b 0)
    (hd : 2 ≤ h b (k-1)) (hr : Rec b k D) : 2^D < b.length^k := by
  have hc := quantitative hk h0 hd hr
  by_cases hz : D = 0
  · rw [hz, Nat.pow_zero]
    have hn : 2 ≤ b.length := Nat.le_trans hd (List.length_filter_le _ _)
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have hl := Nat.pow_pos (n:=k) (show 0 < b.length by omega)
      have hs := Nat.mul_le_mul hl hn
      simpa using hs
  · have hp : 1 < 2^D := Nat.one_lt_two_pow (by omega)
    rw [Nat.succ_mul] at hc
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    omega

theorem excludes {b : List Nat} {k m n : Nat} (hk : 0 < k) (h0 : 1 ≤ h b 0)
    (hd : 2 ≤ h b (k-1)) (hr : Rec b k m)
    (hsize : b.length ≤ 2*n) (hrows : (2*n)^k ≤ 2^m) : False :=
  Nat.not_le_of_lt (strict hk h0 hd hr)
    (Nat.le_trans (Nat.pow_le_pow_left hsize k) hrows)
end F6
