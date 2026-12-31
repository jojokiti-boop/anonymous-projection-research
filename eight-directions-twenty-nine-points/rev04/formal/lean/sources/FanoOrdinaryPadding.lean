import FanoNodup
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
namespace Fano
noncomputable section
theorem padded_nodup (a b : Fin 7 → ℝ) (r : ℕ) :
    ∃ U V : Multiset Pt, U.card = 15+r ∧ V.card = 15+r ∧ U ≠ V ∧
      U.Nodup ∧ V.Nodup ∧
      ∀ i : Fin 7, U.map (fun p => a i * p.1 + b i * p.2) =
                   V.map (fun p => a i * p.1 + b i * p.2) := by
  classical
  induction r with
  | zero =>
    simpa only [Nat.add_zero] using all_rows_nodup a b
  | succ r ih =>
    obtain ⟨U,V,l,q,ne,nu,nv,eq⟩ := ih
    letI : Infinite Pt := Infinite.of_injective (fun n : ℕ => ((n : ℝ), (0 : ℝ))) (by
      intro m n h
      exact Nat.cast_injective (congrArg Prod.fst h))
    obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset (U+V).toFinset
    have hu : p ∉ U := fun h => hp (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl h)))
    have hv : p ∉ V := fun h => hp (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h)))
    let T : Multiset Pt := {p}
    have ht : T.card = 1 := by simp [T]
    have nU : (U+T).Nodup := Multiset.nodup_add.mpr
      ⟨nu, by simp [T], by simpa [T] using hu⟩
    have nV : (V+T).Nodup := Multiset.nodup_add.mpr
      ⟨nv, by simp [T], by simpa [T] using hv⟩
    refine ⟨U+T,V+T,by simp [Multiset.card_add,l,ht,Nat.add_assoc],
      by simp [Multiset.card_add,q,ht,Nat.add_assoc],
      fun h => ne (Multiset.add_left_inj.mp h), nU,nV,?_⟩
    intro i
    rw [Multiset.map_add,Multiset.map_add,eq i]

theorem padded_finset (a b : Fin 7 → ℝ) (r : ℕ) :
    ∃ U V : Finset Pt, U.card = 15+r ∧ V.card = 15+r ∧ U ≠ V ∧
      ∀ i : Fin 7, U.val.map (fun p => a i * p.1 + b i * p.2) =
                   V.val.map (fun p => a i * p.1 + b i * p.2) := by
  obtain ⟨U,V,l,r',ne,nu,nv,eq⟩ := padded_nodup a b r
  exact ⟨⟨U,nu⟩,⟨V,nv⟩,l,r',(fun h => ne (congrArg Finset.val h)),eq⟩

end
end Fano
#print axioms Fano.padded_nodup
#print axioms Fano.padded_finset

