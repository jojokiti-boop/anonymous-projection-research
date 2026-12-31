import Base24

open Module LinearMap F18 F19 F21 F23
noncomputable section
namespace F24

/-- The rank-one solutions built from a common line leave room for the
given rank-four solution. No spark or rationality condition is needed. -/
def PlaneStrictClaim : Prop :=
  ∀ {k : ℕ} (H : Arr23 k) (C : Fin (2*k) → RMap Slots23 Labels)
    (A : RMap (Fin k) Slots23), finrank ℝ (range A) = 4 →
    (∀ i, C i (A (H i)) = 0) → ∀ p : Finset (Fin (2*k)),
    let L := fun i => (ker (C i)).comap (range A).subtype
    (∃ w : range A, w ≠ 0 ∧ ∀ i ∈ p, w ∈ L i) →
    p.card + 1 ≤ k + finrank ℝ (ker (incidence C H))

/-- Counts for an arbitrary selection of slots, typically the planes.
All statements concern the full intersections in the image. -/
def PlaneClaim : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ (H : Arr23 k), fullSpark21 (K := ℝ) k H →
    ∀ (C : Fin (2*k) → RMap Slots23 Labels) (A : RMap (Fin k) Slots23),
    finrank ℝ (range A) = 4 → (∀ i, C i (A (H i)) = 0) →
    ∀ p : Finset (Fin (2*k)),
    let L := fun i => (ker (C i)).comap (range A).subtype
    let U := ⨆ i : p, L i.val
    ((∃ w : range A, w ≠ 0 ∧ ∀ i ∈ p, w ∈ L i) →
      p.card ≤ k + finrank ℝ (ker (incidence C H))) ∧
    (k ≤ p.card → finrank ℝ U = 4) ∧
    (p.card = k-1 → 3 ≤ finrank ℝ U)

end F24
