import Bridge

noncomputable section
open LinearMap Module F18 F19
open scoped Finset
namespace F21

/-- Independence of every subfamily of size at most k. -/
def fullSpark21 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (k : ℕ) (H : Fin (2*k) → V) : Prop :=
  ∀ s : Finset (Fin (2*k)), #s ≤ k → LinearIndependent K (fun i : s => H i)

/-- The actual intersection in the ambient space. -/
def slotDim21 {K V E W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
    {k : ℕ} (C : Fin (2*k) → E →ₗ[K] W) (A : V →ₗ[K] E) (i : Fin (2*k)) :=
  finrank K (range A ⊓ ker (C i) : Submodule K E)

/-- For any positive k, extract a projective frame from any k+1 or more
selected slots, with no normalization of the additional column. -/
def FrameChoiceClaim : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k : ℕ}, 0 < k → finrank K V = k → ∀ H : Fin (2*k) → V,
    fullSpark21 (K := K) k H → ∀ s : Finset (Fin (2*k)), k+1 ≤ #s →
    ∃ e : Basis (Fin k) K V, (∀ j, ∃ i ∈ s, H i = e j) ∧
      ∃ i ∈ s, ∀ j, e.coord j (H i) ≠ 0

/-- Every rank maximum, with no assumed column frame or infinitesimal motion.
If at least k+1 intersections are lines, the exact alternating rank plus the
sum of actual intersection dimensions is k²+1. -/
def FrameRankClaim : Prop :=
  ∀ {K V E W : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {k : ℕ}, 0 < k → finrank K V = k → finrank K E = 2*k →
    ∀ (C : Fin (2*k) → E →ₗ[K] W) (H J : Fin (2*k) → V)
      (A B : V →ₗ[K] E) (b : E ≃ₗ[K] (E →ₗ[K] K)),
    (∀ L : Fin (2*k) → V, finrank K (range (incidence C L)) ≤ finrank K (range (incidence C H))) →
    fullSpark21 (K := K) k H →
    (∀ d : V →ₗ[K] V →ₗ[K] K, ∑ i, d (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    (∀ i, C i (A (H i)) = 0) → (∀ i, C i (B (J i)) = 0) →
    Function.Injective A → Function.Injective B →
    k+1 ≤ #{i | slotDim21 C A i = 1} →
    ∃ Ω : (Fin (2*k) → V) →ₗ[K] (Fin (2*k) → V) →ₗ[K] K,
      (∀ F, Ω F F = 0) ∧ ker Ω = range (trivialChanges C A H) ∧
      Even (finrank K (range Ω)) ∧
      finrank K (range Ω) + (∑ i, slotDim21 C A i) = k*k+1

/-- In dimension four the frame and the line count need not be supplied.
For any perfect pairing and any fixed null slot constraints the intersection
sums eight and ten are both impossible, including degenerate images. -/
def FrameExclusionClaim : Prop :=
  ∀ {K V E W : Type} [Field K] [Infinite K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W],
    finrank K V = 4 → finrank K E = 8 →
    ∀ (C : Fin 8 → E →ₗ[K] W) (H J : Fin 8 → V)
      (A B : V →ₗ[K] E) (b : E ≃ₗ[K] (E →ₗ[K] K)),
    (∀ L : Fin 8 → V, finrank K (range (incidence C L)) ≤ finrank K (range (incidence C H))) →
    fullSpark21 (K := K) 4 H →
    (∀ d : V →ₗ[K] V →ₗ[K] K, ∑ i, d (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ →
    (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
    (∀ i, C i (A (H i)) = 0) → (∀ i, C i (B (J i)) = 0) →
    Function.Injective A → Function.Injective B →
    (let s := ∑ i, slotDim21 (k := 4) C A i
     s ≠ 8 ∧ s ≠ 10)
end F21
