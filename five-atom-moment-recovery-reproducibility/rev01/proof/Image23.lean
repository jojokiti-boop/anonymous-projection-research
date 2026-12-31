import Image23Target
import Real23
import Onto23
import Transfer23
import Pairs23
import Generic23
open Module LinearMap F18 F22
open scoped Classical
noncomputable section
namespace F23

theorem complete23 {I V E W : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype W]
    (C : I → RMap E W) (c : fixed23 ℚ C) (H : I → V → ℝ)
    (hi : Function.Injective (val22 (Function.uncurry H)))
    (A : RMap V E) (ha : ∀ i, C i (A (H i)) = 0) (m : motion23 C H A) : image23 C H A := by
  obtain ⟨eq,rep⟩ := differentialClaim C c H hi A ha m
  refine ⟨ha,m,pivotClaim (range A),ontoClaim C c H A ha m,eq,
    flagsClaim C H A ha m,transferClaim C c H A m,?_⟩
  intro bad z
  constructor
  · exact fun h i => Submodule.mem_sup_left h
  intro h
  have ex : ∃ v, A v = 0 ∧ v ≠ 0 := by
    by_contra! he
    exact bad (ker_eq_bot.mp (ker_eq_bot'.mpr he))
  obtain ⟨v,hv,nv⟩ := ex
  obtain ⟨f,hf,_⟩ := (⊥ : Submodule ℝ (V → ℝ)).exists_dual_map_eq_bot_of_notMem
    (show v ∉ (⊥ : Submodule ℝ (V → ℝ)) from nv) inferInstance
  let Y := f.smulRight z
  have per (i) : ∃ x, C i (Y (H i)) = C i (A x) := by
    obtain ⟨_,⟨w,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp (h i)
    refine ⟨f (H i) • w,?_⟩
    change C i (f (H i) • (A w + u)) = _
    rw [map_smul,map_add,mem_ker.mp hu,add_zero,map_smul,map_smul]
  choose F he using per
  obtain ⟨g,hg⟩ := rep F Y (funext he)
  have e := hg v
  rw [show A.rangeRestrict v = 0 from Subtype.ext hv,map_zero] at e
  apply ((range A).smul_mem_iff hf).mp
  have t := mem_ker.mpr e
  rw [Submodule.ker_mkQ] at t
  exact t

theorem imageClaim : ImageClaim := by
  intro I V E W _ _ _ _ C c H hi
  obtain ⟨J,j,p,b,hp,ex,hm⟩ := realClaim C c H hi
  exact ⟨J,j,p,b,hp,ex,fun t h => complete23 C c H hi _
    (fun i => congrFun (mem_ker.mp (b.symm t).property) i) (hm t h)⟩

theorem chartClaim : ChartClaim := by
  intro I V E W _ _ _ _ C c H hi
  have ca : fixed23 ℚ C := by
    intro i e w
    obtain ⟨q,hq⟩ := c i e w
    rw [hq]
    exact isAlgebraic_algebraMap (A := ℝ) q
  obtain ⟨top,G,g,gen,h⟩ := genericClaim C c H hi
  refine ⟨G,g,gen,extendClaim _ hi,?_⟩
  intro t ht
  obtain ⟨A,a,ha,pr,_⟩ := h t ht
  have mo := redundantClaim C ca H G g gen t ht A a ha
  exact ⟨A,a,top,pr,pairsClaim C c H G g gen t ht A a ha,complete23 C ca H hi A ha mo⟩

end F23
