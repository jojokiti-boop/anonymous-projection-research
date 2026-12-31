import LogarithmicBound

namespace Erasure
noncomputable section
open Finset
universe u

theorem universal_weighted_erasure (m n d : ℕ) :
    ∃ t : Fin m → ℕ, Function.Injective t ∧
      (∀ i, 0 < t i ∧ t i ≤ m * boxWidth m (2*n) d) ∧
      ∀ (G : Type u) [AddCommGroup G] (D : ℕ),
        0 < D → (2*n)^(d+1) ≤ 2^D →
        ∀ (T : Finset (Fin m)), D ≤ T.card →
        ∀ P Q : Point d →₀ G,
          P.support.card ≤ n → Q.support.card ≤ n →
          (∀ a ∈ T, scan (frame t) P a = scan (frame t) Q a) → P = Q := by
  obtain ⟨t,inj,b,h⟩ := isolating_frame m (2*n) d
  refine ⟨t,inj,b,?_⟩
  intro G inst D posD cut T many P Q hp hq eq
  exact unique_weight _ (h D posD cut) T many P Q hp hq eq

end
end Erasure
#print axioms Erasure.universal_weighted_erasure
