import SkewTarget
open LinearMap Module
namespace F19

private theorem oddAux {K Z W : Type} [Field K] [NeZero (2 : K)]
    [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : Z →ₗ[K] W) (j : W →ₗ[K] Z →ₗ[K] K)
    (onto : Function.Surjective f) (inj : Function.Injective j)
    (skew : ∀ x y, j (f x) y + j (f y) x = 0) : Even (finrank K W) := by
  let C := j.flip
  have descend : ker f ≤ ker C := by
    intro x hx
    apply mem_ker.mpr
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := onto z
    change j (f y) x = 0
    simpa only [mem_ker.mp hx,map_zero,zero_apply,zero_add] using skew x y
  have sep (g : W) (hg : ∀ x, C x g = 0) : g = 0 := by
    apply inj
    rw [map_zero]
    apply LinearMap.ext
    intro x
    exact hg x
  exact (F18.parityClaim f C descend sep (fun x y => skew y x)).2

set_option maxHeartbeats 500000 in
theorem skewRank {K Z : Type} [Field K] [NeZero (2 : K)]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (Ω : Z →ₗ[K] Z →ₗ[K] K) (skew : ∀ x y, Ω x y + Ω y x = 0) :
    Even (finrank K (range Ω)) := by
  exact oddAux (K := K) (Z := Z) (W := ↥(range Ω)) Ω.rangeRestrict (range Ω).subtype
    (LinearMap.range_eq_top.mp Ω.range_rangeRestrict)
    (range Ω).subtype_injective skew

theorem skewClaim : SkewClaim := by
  classical
  intro K Z X Y _ _ _ _ _ _ _ _ _ _ _ L h hm a w ha hw
  have bd (z : Z) (t : K) :
      finrank K (range (t • L h - L z)) ≤ finrank K (range (L h)) := by
    have h1 := hm (t • h - z)
    rw [map_sub,map_smul] at h1
    exact h1
  have lift (u : Z) : ∃ b, L h b = L u a := F18.pencilClaim (L h) (L u) (bd u) a ha
  choose b hb using lift
  have diag (u : Z) (x : X) (hx : L h x = L u a) : w (L u x) = 0 := by
    obtain ⟨y,hy⟩ := secondClaim (L h) (L u) (bd u) a x ha hx
    rw [← hy, hw]
  have cross (u : Z) (x : X) (hx : L h x = L u a) (v : Z) :
      w (L v x) + w (L u (b v)) = 0 := by
    have s := diag (u+v) (x+b v) (by rw [map_add,hx,hb,map_add,add_apply])
    simp only [map_add,add_apply,diag u x hx,diag v (b v) (hb v),zero_add,add_zero] at s
    exact s
  have neg (u v : Z) : w (L v (b u)) = -w (L u (b v)) :=
    eq_neg_of_add_eq_zero_left (cross u _ (hb u) v)
  let Ω : Z →ₗ[K] Z →ₗ[K] K :=
    { toFun u := w.comp (L.flip (b u))
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        change w (L x (b (u+v))) = w (L x (b u)) + w (L x (b v))
        rw [neg,neg u x,neg v x,map_add,add_apply,map_add,neg_add]
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro x
        change w (L x (b (c • u))) = c * w (L x (b u))
        rw [neg,neg u x,map_smul,smul_apply,map_smul,smul_eq_mul,mul_neg] }
  have skew (u v : Z) : Ω u v + Ω v u = 0 := cross u _ (hb u) v
  refine ⟨Ω,fun u => ⟨b u,hb u⟩,?_,fun u => diag u _ (hb u),skew,?_⟩
  · intro u x hx v
    exact (neg u v).trans (eq_neg_of_add_eq_zero_left (cross u x hx v)).symm
  · exact skewRank Ω skew
end F19
