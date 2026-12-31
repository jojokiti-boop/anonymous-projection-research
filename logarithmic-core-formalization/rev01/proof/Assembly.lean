import Kraft
import Cokernel
import Mobility

/-! A joint interface for the local deletion and triangular presentation.
The vector spaces X and Y represent a complement and the deletion quotient.
The three size hypotheses are the two restriction bounds and the evaluation
kernel identity. Evaluation and multiplication are abstract input maps. -/
noncomputable section
namespace F6
open Module Finset
variable {K ι : Type} [Field K]

def LocalTest (K ι : Type) [Field K] (count z z' : ℕ) : Prop :=
  ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module K X)
    (_ : AddCommGroup Y) (_ : Module K Y) (_ : Module.Finite K Y)
    (B : ι → ι → Prop) (A : ι → Prop) (q : ι → K) (E : X → ι → K) (Q : X →ₗ[K] Y),
    Mobile B A q ∧
    (∀ a x y, B x y → E a x = E a y) ∧
    (∀ a b, (∀ v, A v → E a v = E b v) → a = b) ∧
    (∀ a b, Q a = Q b → ∀ x y, B x y →
      q x * (E a x - E b x) = q y * (E a y - E b y)) ∧
    count ≤ finrank K X + z' ∧ finrank K Y ≤ z

theorem local_bound {count z z' : ℕ} (h : LocalTest K ι count z z') :
    count ≤ z + z' := by
  obtain ⟨X,Y,gx,mx,gy,my,fy,B,A,q,E,Q,hq,hE,hsep,hker,h1,h2⟩ := h
  letI := gx
  letI := mx
  letI := gy
  letI := my
  letI := fy
  have hi := product_injective E Q hq hE hsep hker
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  omega

variable [Fintype ι] [DecidableEq ι] {m : ℕ}
def Presentation (s : Fin m → K) (b : ι → ℕ) (z : Fin m → Finset ι → ℕ) : Prop :=
  ∀ J : Finset ι,
    ∃ (P : Fin m → (J → K) →ₗ[K] (J → K))
      (r : J → ℕ → ℕ) (T : J → Finset (J × ℕ)) (c : J → J × ℕ → K),
      (∀ i, z i J = finrank K (LinearMap.ker (P i))) ∧
      (∀ v, ∀ a ∈ T v, ∀ j, r a.1 (a.2+j) < r v (b v + j)) ∧
      (∀ i (v : J), s i ^ b v • (Pi.single v (1:K) : J → K) -
        (∑ a ∈ T v, (c v a * s i ^ a.2) • (Pi.single a.1 (1:K) : J → K)) ∈
          LinearMap.range (P i))

theorem assembled {s : Fin m → K} (hs : Function.Injective s)
    {D b : ι → ℕ} {u : ℝ} {w : ι → ℝ}
    (A : Fin m → ι → ℕ) (hD : ∀ v, D v = ∑ i, A i v)
    (z : Fin m → Finset ι → ℕ) (hp : Presentation s b z)
    (hl : ∀ y : ℝ, 0 < y → ∀ i,
      let S := univ.filter (fun v => y ≤ w v)
      let T := univ.filter (fun v => y ≤ u*w v)
      LocalTest K ι (∑ v ∈ T, A i v) (z i S) (z i T)) :
    RowBudget m D b u w := by
  refine ⟨A,z,hD,?_,fun y hy i => local_bound (hl y hy i)⟩
  intro J
  obtain ⟨P,r,T,c,hz,ht,he⟩ := hp J
  simp_rw [hz]
  have h := triangular_budget s hs P (fun v => b v) r T c ht he
  rw [← Finset.sum_attach J b]
  exact h

theorem from_local {s : Fin m → K} (hs : Function.Injective s)
    {D : ι → ℕ} {k : ℕ} (hk : 2 ≤ k) (hD : ∀ v, D v ≤ m)
    (A : Fin m → ι → ℕ) (hA : ∀ v, D v = ∑ i, A i v)
    (C : Finset (ι → ℕ)) (hn : C.Nonempty) (hb : ∀ b ∈ C, Seeds k b)
    (hdata : ∀ t : ℝ, 0 < t → t < 1 → ∃ b ∈ C,
       (∀ c ∈ C, ∀ y : ℝ, 0 < y → hits k D c t y ≤ hits k D b t y) ∧
       ∃ z : Fin m → Finset ι → ℕ, Presentation s b z ∧
       (∀ y : ℝ, 0 < y → ∀ i,
         let S := univ.filter (fun v => y ≤ score k D b t v)
         let T := univ.filter (fun v => y ≤ t^k * score k D b t v)
         LocalTest K ι (∑ v ∈ T, A i v) (z i S) (z i T))) :
    1 < ∑ v, (2:ℝ) ^ (-(D v : ℝ)/(k:ℝ)) := by
  apply kraft_strict (m:=m) hk
  refine ⟨hD,C,hn,hb,?_⟩
  intro t h0 h1
  obtain ⟨b,hmem,hmax,z,hp,hlocal⟩ := hdata t h0 h1
  exact ⟨b,hmem,hmax,assembled hs A hA z hp hlocal⟩

end F6
