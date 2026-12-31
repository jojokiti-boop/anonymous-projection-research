import Fano
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finite.Card
import Mathlib.Tactic.FieldSimp

/-!
Exact arbitrary-row formulation. Zero, repeated and proportional rows are
all allowed. The plane has its two standard real coordinates.
-/
namespace Fano
noncomputable section
open Finset

theorem chart (a b : Fin 7 → ℝ) :
    ∃ (c : ℝ) (s : Fin 7 → ℝ), StrictMono s ∧ ∀ i, ∃ j,
      b i = (a i + c * b i) * s j := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset
    (univ.image (fun i => -a i / b i))
  let r := fun i => b i / (a i + c * b i)
  have hle : (univ.image r).card ≤ 7 := card_image_le.trans (by simp)
  obtain ⟨T,sub,sz⟩ := Infinite.exists_superset_card_eq (univ.image r) 7 hle
  refine ⟨c,T.orderEmbOfFin sz,(T.orderEmbOfFin sz).strictMono,?_⟩
  intro i
  have mem : r i ∈ Set.range (T.orderEmbOfFin sz) := by
    rw [range_orderEmbOfFin]
    exact sub (mem_image_of_mem _ (mem_univ i))
  obtain ⟨j,hj⟩ := mem
  refine ⟨j,?_⟩
  rw [hj]
  by_cases z : b i = 0
  · simp [r,z]
  have nz : a i + c*b i ≠ 0 := by
    intro e
    apply hc
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    apply (div_eq_iff z).mpr
    exact (eq_neg_of_add_eq_zero_right e).symm
  exact (mul_div_cancel₀ (b i) nz).symm

theorem all_rows (a b : Fin 7 → ℝ) :
    ∃ U V : Multiset (ℝ × ℝ), U.card = 15 ∧ V.card = 15 ∧ U ≠ V ∧
      ∀ i : Fin 7, U.map (fun p => a i * p.1 + b i * p.2) =
                   V.map (fun p => a i * p.1 + b i * p.2) := by
  obtain ⟨c,s,h,cover⟩ := chart a b
  obtain ⟨U,V,l,r,ne,eq⟩ := fifteen s h
  let F : Pt → Pt := fun p => (p.1,p.2+c*p.1)
  have inj : Function.Injective F := by
    have li : Function.LeftInverse (fun p : Pt => (p.1,p.2-c*p.1)) F := by
      intro p
      simp [F]
    exact li.injective
  refine ⟨U.map F,V.map F,(Multiset.card_map _ _).trans l,
    (Multiset.card_map _ _).trans r, (Multiset.map_injective inj).ne ne,?_⟩
  intro i
  obtain ⟨j,hj⟩ := cover i
  let D := fun t : ℝ => (a i+c*b i)*t
  have chart_eq : (fun p : Pt => a i * p.1 + b i * p.2) ∘ F =
      D ∘ (fun p : Pt => p.1 + s j * p.2) := by
    funext p
    change a i*p.1 + b i*(p.2+c*p.1) = (a i+c*b i)*(p.1+s j*p.2)
    calc
      _ = (a i+c*b i)*p.1 + b i*p.2 := by ring
      _ = (a i+c*b i)*(p.1+s j*p.2) := by rw [mul_add,←mul_assoc,←hj]
  rw [Multiset.map_map, Multiset.map_map, chart_eq,
    ←Multiset.map_map, ←Multiset.map_map, eq j]

theorem padded (a b : Fin 7 → ℝ) (r : ℕ) :
    ∃ U V : Multiset (ℝ × ℝ), U.card = 15+r ∧ V.card = 15+r ∧ U ≠ V ∧
      ∀ i : Fin 7, U.map (fun p => a i * p.1 + b i * p.2) =
                   V.map (fun p => a i * p.1 + b i * p.2) := by
  obtain ⟨U,V,l,q,ne,eq⟩ := all_rows a b
  let T : Multiset Pt := ↑(List.replicate r ((0:ℝ),(0:ℝ)))
  have ht : T.card = r := by simp [T]
  refine ⟨U+T,V+T,by rw [Multiset.card_add,l,ht],by rw [Multiset.card_add,q,ht],
    fun h => ne (Multiset.add_left_inj.mp h),?_⟩
  intro i
  rw [Multiset.map_add,Multiset.map_add,eq i]

end
end Fano

#check @Fano.all_rows
#print axioms Fano.all_rows
#check @Fano.padded
#print axioms Fano.padded
