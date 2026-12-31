import Layer

/-!
# Why a nonconstant row multiplier yields an injection

This is the local algebraic step before the dimension comparison.
No values of the original tuple or of the multiplier are assumed nonzero.
-/
namespace F6

variable {ι F : Type} [Field F]

/-- The multiplier distinguishes some pair in each active block.
The distinguished members need not include the label under test. -/
def Mobile (B : ι → ι → Prop) (A : ι → Prop) (q : ι → F) : Prop :=
  ∀ v, A v → ∃ x y, B v x ∧ B v y ∧ q x ≠ q y

/-- Values of an input and its product constant on every block force
the input to vanish on every mobile block. -/
theorem product_vanishes {B : ι → ι → Prop} {A : ι → Prop} {q e : ι → F}
    (hq : Mobile B A q)
    (he : ∀ x y, B x y → e x = e y)
    (hp : ∀ x y, B x y → q x * e x = q y * e y) :
    ∀ v, A v → e v = 0 := by
  intro v hv
  obtain ⟨x,y,hx,hy,hne⟩ := hq v hv
  have h := (hp v x hx).symm.trans (hp v y hy)
  rw [← he v x hx, ← he v y hy] at h
  by_contra h0
  exact hne (mul_right_cancel₀ h0 h)

/-- E records evaluation on a chosen complement. Q records its image
modulo the all-rows subspace after multiplication. -/
theorem product_injective {B : ι → ι → Prop} {A : ι → Prop} {q : ι → F}
    {X Y : Type} (E : X → ι → F) (Q : X → Y)
    (hq : Mobile B A q)
    (he : ∀ a x y, B x y → E a x = E a y)
    (hsep : ∀ a b, (∀ v, A v → E a v = E b v) → a = b)
    (hker : ∀ a b, Q a = Q b → ∀ x y, B x y →
      q x * (E a x - E b x) = q y * (E a y - E b y)) :
    Function.Injective Q := by
  intro a b hab
  have hconst : ∀ x y, B x y → E a x - E b x = E a y - E b y := by
    intro x y h
    rw [he a x y h, he b x y h]
  exact hsep a b (fun v hv => sub_eq_zero.mp
    (product_vanishes (e := fun x => E a x - E b x) hq hconst (hker a b hab) v hv))

/-- A constant multiplier on an active equivalence class makes
the vanishing implication fail, witnessed by its indicator. -/
theorem mobile_iff {B : ι → ι → Prop} {A : ι → Prop} {q : ι → F}
    (hB : Equivalence B) :
    Mobile B A q ↔
      ∀ e : ι → F, (∀ x y, B x y → e x = e y) →
        (∀ x y, B x y → q x * e x = q y * e y) →
        ∀ v, A v → e v = 0 := by
  classical
  refine ⟨fun h _ he hp => product_vanishes h he hp, ?_⟩
  intro h v hv
  by_contra hn
  let e := fun x => if B v x then (1 : F) else 0
  have iffB (x y : ι) (hxy : B x y) : B v x ↔ B v y :=
    ⟨fun hx => hB.trans hx hxy, fun hy => hB.trans hy (hB.symm hxy)⟩
  have he : ∀ x y, B x y → e x = e y := by
    intro x y hxy
    simp only [e,iffB x y hxy]
  have hp : ∀ x y, B x y → q x * e x = q y * e y := by
    intro x y hxy
    by_cases hx : B v x
    · have hq : q x = q y := by
        by_contra hne
        exact hn ⟨x,y,hx,hB.trans hx hxy,hne⟩
      rw [hq, he x y hxy]
    · rw [← he x y hxy]
      simp [e,hx]
  have hx := h e he hp v hv
  simp [e,hB.refl v] at hx

end F6
