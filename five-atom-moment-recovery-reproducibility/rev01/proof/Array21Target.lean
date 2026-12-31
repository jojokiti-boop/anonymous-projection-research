import Frame21
import Generic20

noncomputable section
open LinearMap Module F18 F19 F20
namespace F21

/-- Evaluation of rational polynomials at all entries is injective. -/
def SparkArrayClaim : Prop :=
  ∀ {k : ℕ} (H : Fin (2*k) → Fin k → ℝ),
    Function.Injective (atArray H) → fullSpark21 (K := ℝ) k H

/-- Every spanning Gale partner of a full spark array is full spark. -/
def GaleSparkClaim : Prop :=
  ∀ {K : Type} [Field K] {k : ℕ} (H J : Fin (2*k) → Fin k → K),
    fullSpark21 (K := K) k H →
    (∀ d : (Fin k → K) →ₗ[K] (Fin k → K) →ₗ[K] K, ∑ i, d (H i) (J i) = 0) →
    Submodule.span K (Set.range J) = ⊤ → fullSpark21 (K := K) k J

def arrayLeft21 {k : ℕ} (i : Fin k) : Fin (2*k) :=
  (finCongr (two_mul k)).symm (Fin.castAdd k i)

def arrayRight21 {k : ℕ} (i : Fin k) : Fin (2*k) :=
  (finCongr (two_mul k)).symm (Fin.natAdd k i)

/-- If e is the basis of the first block, this gives columns [-Lᵀ | I]
where L has the coordinates of the remaining columns in that basis. -/
def normalizedGale21 {k : ℕ} (H : Fin (2*k) → Fin k → ℝ)
    (e : Basis (Fin k) ℝ (Fin k → ℝ)) : Fin (2*k) → Fin k → ℝ :=
  fun i => Fin.append (fun j a => - e.repr (H (arrayRight21 a)) j)
    (fun a => Pi.single a 1) (finCongr (two_mul k) i)

def GaleArrayClaim : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ H : Fin (2*k) → Fin k → ℝ, Function.Injective (atArray H) →
    ∃ e : Basis (Fin k) ℝ (Fin k → ℝ), (∀ j, e j = H (arrayLeft21 j)) ∧
      (let J := normalizedGale21 H e
       (∀ a, J (arrayRight21 a) = Pi.single a 1) ∧
       (∀ d : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ, ∑ i, d (H i) (J i) = 0) ∧
       Submodule.span ℝ (Set.range J) = ⊤ ∧ fullSpark21 (K := ℝ) k J)

/-- With independent entries, the Gale columns, the two full spark
conditions and orthogonality need no separate hypotheses. Maximality
is still explicit since this statement allows arbitrary real constraints. -/
def ArrayExclusionClaim : Prop :=
  ∀ H : Fin 8 → Fin 4 → ℝ, Function.Injective (atArray H) →
    ∃ e : Basis (Fin 4) ℝ (Fin 4 → ℝ), (∀ j, e j = H (arrayLeft21 j)) ∧
      ∀ {E W : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
        [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      finrank ℝ E = 8 →
      ∀ (C : Fin 8 → E →ₗ[ℝ] W) (A B : (Fin 4 → ℝ) →ₗ[ℝ] E)
        (b : E ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ)),
      (∀ L : Fin 8 → Fin 4 → ℝ,
        finrank ℝ (range (incidence C L)) ≤ finrank ℝ (range (incidence C H))) →
      (∀ i x y, C i x = 0 → C i y = 0 → b x y = 0) →
      (∀ i, C i (A (H i)) = 0) → (∀ i, C i (B (normalizedGale21 H e i)) = 0) →
      Function.Injective A → Function.Injective B →
      (let s := ∑ i, slotDim21 (k := 4) C A i
       s ≠ 8 ∧ s ≠ 10)
end F21
