import WeightsTarget
open scoped Classical
open Submodule
noncomputable section
namespace F18

private def blocks {n m : ℕ} (X Y : Fin m → Fin n → ℝ) : Set (Block n) :=
  {B | ∃ (j : Fin m) (t : ℝ), B = ({i | X j i = t}, {i | Y j i = t})}

private theorem as_blocks {n m} (X Y : Fin m → Fin n → ℝ) (w : Masses n) :
    agree w X Y ↔ ∀ B ∈ blocks X Y, balanced w B := by
  constructor
  · rintro h _ ⟨j,t,rfl⟩
    simpa [balanced] using h j t
  · intro h j t
    simpa [balanced] using h _ ⟨j,t,rfl⟩

private theorem extend_test {n} {s : Set (Masses n)} (u v : Fin n → ℝ)
    (h : ∀ w ∈ s, equalSum w u v) {z} (hz : z ∈ span ℝ s) :
    equalSum z u v := by
  induction hz using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero => simp [equalSum]
  | add x y _ _ hx hy =>
    unfold equalSum at *
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    unfold equalSum at *
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, hx]

theorem menuClaim : MenuClaim := by
  classical
  intro n D
  let S (B : Set (Block n)) := {w ∈ D | ∀ b ∈ B, balanced w b}
  choose t sub _ sz _ using fun B => Submodule.exists_finset_span_eq_linearIndepOn ℝ (S B)
  let T := Finset.univ.biUnion t
  have valid : (↑T : Set _) ⊆ D := by
    intro w hw
    obtain ⟨B,_,hb⟩ := Finset.mem_biUnion.mp (show w ∈ T from hw)
    exact (sub B hb).1
  refine ⟨T,valid,?_⟩
  intro m X Y u v
  refine ⟨fun h w hw => h w (valid hw), ?_⟩
  intro h w hw ha
  let B := blocks X Y
  have mem : w ∈ S B := ⟨hw,(as_blocks X Y w).mp ha⟩
  apply extend_test (s := ↑(t B)) u v
  · intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, hx⟩)
      ((as_blocks X Y x).mpr (sub B hx).2)
  · rw [sz B]
    exact subset_span mem

theorem fiveMenuClaim : FiveMenuClaim := by
  obtain ⟨T,hT,h⟩ := menuClaim 5 (nonnegative 5)
  refine ⟨T,hT,?_⟩
  intro k H
  refine ⟨fun f X Y w hw => f X Y w (hT hw), ?_⟩
  intro f X Y w hw eq a b
  exact (h _ (reports H X) (reports H Y) (fun i => X i a * X i b)
    (fun i => Y i a * Y i b)).mpr (fun z hz e => f X Y z hz e a b) w hw eq

theorem witnessClaim : WitnessClaim := by
  intro n D
  obtain ⟨T,hT,h⟩ := menuClaim n D
  refine ⟨T,hT,?_⟩
  intro k m H X Y a b w hw eq ne
  by_contra no
  apply ne
  apply (h m (reports H X) (reports H Y) _ _).mpr _ w hw eq
  intro z hz e
  by_contra fail
  exact no ⟨z,hz,e,fail⟩
end F18
