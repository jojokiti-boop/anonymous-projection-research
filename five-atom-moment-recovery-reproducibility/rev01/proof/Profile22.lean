import Profile22Target
import ChartPair22
import PolyRank22
open LinearMap Module Submodule
noncomputable section
namespace F22
private theorem evmem22 {D I : Type} [Fintype I] (G : (D → ℝ) → I → I → ℝ) (a t) :
    eval22 G a t ∈ span ℝ (Set.range (G a)) :=
  sum_mem (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i)))

theorem profileClaim : ProfileClaim := by
  intro D I J _ _ L p a ia
  have ma := polyRankClaim L p a ia
  obtain ⟨G,gp,ga,_⟩ := chartPairClaim L p a a ia ma ma
  refine ⟨ma,G,gp,ga,?_⟩
  intro t it
  refine ⟨ga ▸ evmem22 G a t,?_⟩
  intro U B _ _ f hf b mb y hy
  obtain ⟨F,fp,fa,fb⟩ := chartPairClaim L p a b ia ma mb
  rw [← fb] at hy
  apply (readRankClaim F fp f hf a t it b y hy).trans
  apply readRankClaim G gp f hf a t it a
  rw [ga,← fa]
  exact evmem22 F a t
end F22
