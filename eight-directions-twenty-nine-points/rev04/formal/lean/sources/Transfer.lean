import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

namespace Eight24
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Forms := Fin 8 → Plane →ₗ[ℝ] ℝ
abbrev PairSpace (n : ℕ) := (Fin n → Plane) × (Fin n → Plane)
abbrev Match (n : ℕ) := Fin 8 → Equiv.Perm (Fin n)

def bag {α : Type} {n : ℕ} (x : Fin n → α) : Multiset α :=
  (Finset.univ : Finset (Fin n)).val.map x

theorem bag_as_list {α : Type} {n : ℕ} (x : Fin n → α) :
    bag x = ↑(List.ofFn x) := by
  have h : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by
    have hf : (Finset.univ : Finset (Fin n)) =
        ⟨↑(List.finRange n), List.nodup_finRange n⟩ := by
      ext i
      change i ∈ (Finset.univ : Finset (Fin n)) ↔ i ∈ (List.finRange n : List (Fin n))
      simp
    exact congrArg Finset.val hf
  rw [bag, h, Multiset.map_coe, List.ofFn_eq_map]

theorem bag_of_size {α : Type} (s : Multiset α) (n : ℕ) (h : s.card = n) :
    ∃ x : Fin n → α, bag x = s := by
  subst n
  induction s using Quotient.inductionOn with
  | _ l =>
    change ∃ x : Fin l.length → α, bag x = ↑l
    exact ⟨l.get, by rw [bag_as_list, List.ofFn_get]⟩

theorem match_bags {α : Type} {n : ℕ} (x y : Fin n → α)
    (h : bag x = bag y) : ∃ e : Equiv.Perm (Fin n), ∀ j, x j = y (e j) := by
  classical
  have card (f : Fin n → α) (z : α) :
      Fintype.card {i // f i = z} = (bag f).count z := by
    rw [Fintype.card_subtype, bag, Multiset.count_map]
    simp only [Finset.card, Finset.filter_val, eq_comm]
  let e (z : α) : {i // x i = z} ≃ {i // y i = z} :=
    Fintype.equivOfCardEq (by rw [card, card, h])
  refine ⟨(Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y)), ?_⟩
  intro i
  exact (e (x i) ⟨i,rfl⟩).property.symm

theorem perm_bags {α : Type} {n : ℕ} (x y : Fin n → α)
    (e : Equiv.Perm (Fin n)) (h : ∀ i, x i = y (e i)) : bag x = bag y := by
  rw [show x = y ∘ e from funext h, bag_as_list, bag_as_list, Multiset.coe_eq_coe]
  exact e.ofFn_comp_perm y
def obs {n : ℕ} (D : Forms) (ρ : Match n) :
    PairSpace n →ₗ[ℝ] (Fin 8 → Fin n → ℝ) where
  toFun p i j := D i (p.1 j) - D i (p.2 (ρ i j))
  map_add' p q := by ext i j; simp [map_add]; abel
  map_smul' a p := by ext i j; simp [map_smul, mul_sub]

def same {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PairSpace n →ₗ[ℝ] (Fin n → Plane) where
  toFun p j := p.1 j - p.2 (σ j)
  map_add' p q := by funext j; simp; abel
  map_smul' a p := by funext j; simp [smul_sub]

def SeparatesThrough (D : Forms) (N : ℕ) : Prop :=
  ∀ A B : Multiset Plane, A.card ≤ N → B.card ≤ N →
    (∀ i, A.map (D i) = B.map (D i)) → A = B

def RankTest (D : Forms) (N : ℕ) : Prop :=
  ∀ n, n ≤ N → ∀ ρ : Match n, ∃ σ : Equiv.Perm (Fin n),
    Module.finrank ℝ (LinearMap.range (obs D ρ)) =
    Module.finrank ℝ (LinearMap.range ((obs D ρ).prod (same σ)))

theorem through_of_rank (D : Forms) (N : ℕ) (test : RankTest D N) :
    SeparatesThrough D N := by
  intro A B hA _ h
  have c : B.card = A.card := by
    simpa using congrArg Multiset.card (h 0).symm
  obtain ⟨x,hx⟩ := bag_of_size A A.card rfl
  obtain ⟨y,hy⟩ := bag_of_size B A.card c
  have hmatch (i : Fin 8) :
      ∃ e : Equiv.Perm (Fin A.card), ∀ j, D i (x j) = D i (y (e j)) := by
    apply match_bags (⇑(D i) ∘ x) (⇑(D i) ∘ y)
    simpa only [← hx, ← hy, bag, Multiset.map_map] using h i
  choose ρ hr using hmatch
  obtain ⟨σ,he⟩ := test _ hA ρ
  let f := obs D ρ
  let g := same σ
  have hle : (LinearMap.ker (f.prod g)) ≤ (LinearMap.ker f) := by rw [LinearMap.ker_prod]; exact inf_le_left
  have hk : (LinearMap.ker (f.prod g)) = (LinearMap.ker f) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h₁ := f.finrank_range_add_finrank_ker
    have h₂ := (f.prod g).finrank_range_add_finrank_ker
    change Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ (LinearMap.range (f.prod g)) at he
    rw [he] at h₁
    exact Nat.add_left_cancel (h₂.trans h₁.symm)
  have hxy : (x,y) ∈ (LinearMap.ker (f.prod g)) := by
    rw [hk, LinearMap.mem_ker]
    funext i j
    exact sub_eq_zero.mpr (hr i j)
  have hs : g (x,y) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hxy)
  exact hx.symm.trans ((perm_bags x y σ fun j => sub_eq_zero.mp (congrFun hs j)).trans hy)

theorem through24_of_rank (D : Forms) (test : RankTest D 24) :
    SeparatesThrough D 24 := through_of_rank D 24 test

/-- Once the observations separate, a single global permutation works
    throughout the kernel of each fixed tuple of row matchings. -/
theorem rank_of_through (D : Forms) (N : ℕ) (sep : SeparatesThrough D N) :
    RankTest D N := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun t : ℕ => (t : ℝ)) Nat.cast_injective
  intro n hn ρ
  let f := obs D ρ
  let K := LinearMap.ker f
  let p (σ : Equiv.Perm (Fin n)) := LinearMap.ker ((same σ).domRestrict K)
  have cover : ∀ u : K, ∃ σ, u ∈ p σ := by
    intro u
    let x := u.val.1
    let y := u.val.2
    have hz : f u.val = 0 := LinearMap.mem_ker.mp u.property
    have hproj (i : Fin 8) : (bag x).map (D i) = (bag y).map (D i) := by
      have hij (j : Fin n) : D i (x j) = D i (y (ρ i j)) :=
        sub_eq_zero.mp (congrFun (congrFun hz i) j)
      simpa only [bag, Multiset.map_map] using
        perm_bags (⇑(D i) ∘ x) (⇑(D i) ∘ y) (ρ i) hij
    have cb (z : Fin n → Plane) : (bag z).card ≤ N := by simpa [bag] using hn
    obtain ⟨σ, hs⟩ := match_bags x y (sep _ _ (cb x) (cb y) hproj)
    refine ⟨σ, LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact sub_eq_zero.mpr (hs j)
  have full : ∃ σ, p σ = ⊤ := by
    by_contra h
    obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p
      (fun σ he => h ⟨σ, he⟩)
    obtain ⟨σ, hs⟩ := cover u
    exact hu σ hs
  obtain ⟨σ, hσ⟩ := full
  refine ⟨σ, ?_⟩
  have hle : K ≤ LinearMap.ker (same σ) := by
    intro u hu
    have he : (⟨u, hu⟩ : K) ∈ p σ := hσ.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)
  have hk : LinearMap.ker (f.prod (same σ)) = LinearMap.ker f := by
    rw [LinearMap.ker_prod, inf_eq_left.mpr hle]
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (f.prod (same σ)).finrank_range_add_finrank_ker
  rw [hk] at h₂
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

/-- Exact equivalence for arbitrary real rows and all sizes up to N. -/
theorem rank_iff_through (D : Forms) (N : ℕ) :
    RankTest D N ↔ SeparatesThrough D N :=
  ⟨through_of_rank D N, rank_of_through D N⟩

theorem rank24_iff_through24 (D : Forms) :
    RankTest D 24 ↔ SeparatesThrough D 24 := rank_iff_through D 24

#print axioms through24_of_rank
#print axioms rank_of_through
#print axioms rank_iff_through
#print axioms rank24_iff_through24
end
end Eight24

