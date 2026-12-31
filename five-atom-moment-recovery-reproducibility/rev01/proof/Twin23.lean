import Twin23Target
import Image23
import Opposite23
open Module LinearMap F18 F22
open scoped Classical
noncomputable section
namespace F23

theorem probeExists23 {k : ℕ} (H : Arr23 k) (hi : Function.Injective (F20.atArray H))
    {E W : Type} [Fintype E] [Fintype W] (C : Fin (2*k) → RMap E W) (c : cuts22 C) :
    ∃ A, probe23 C H A := by
  obtain ⟨_,_,_,⟨t,ht⟩,h⟩ := chartClaim C c H hi
  obtain ⟨A,_,ha⟩ := h t ht
  exact ⟨A,ha⟩

set_option maxHeartbeats 900000 in
theorem twinClaim : TwinClaim := by
  intro k hk H hi
  obtain ⟨J,ji,rel,sp⟩ := oppositeClaim hk H hi
  refine ⟨J,ji,?_⟩
  intro E W _ _ C c
  obtain ⟨A,a⟩ := probeExists23 H hi C c
  obtain ⟨B,b⟩ := probeExists23 J ji C c
  have ha := a.2.2.2.1
  have hb := b.2.2.2.1
  have ab := b.2.1 H a.1 A ha
  have ba := a.2.1 J b.1 B hb
  have r := le_antisymm ab.1 ba.1
  refine ⟨A,B,ji,rel,sp,a,b,r,fun i => le_antisymm (ab.2 i) (ba.2 i),?_,?_⟩
  · intro p
    exact ⟨fun h => a.2.2.1 p h J b.1 B hb, fun h => b.2.2.1 p h H a.1 A ha⟩
  intro Q null
  have ann (i z) (h : C i z = 0) : Q z (B (J i)) = 0 := null i z _ h (hb i)
  let l := fun i => Q.toLinearMap.flip (B (J i))
  have orth (X : RMap (Fin k) E) (hx : ∀ i, C i (X (H i)) = 0) (v u) :
      Q (X v) (B u) = 0 := by
    have co (Y : RMap (Fin k) E) : ∑ i, l i (Y (H i)) = 0 :=
      rel ((Q.toLinearMap.comp Y).compl₂ B)
    have aa := F18.cokernelClaim C H a.1 X l hx ann co
    have m : Submodule.span ℝ (Set.range J) ≤ ker ((Q (X v)).comp B) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact aa i v
    rw [sp] at m
    exact m (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ (Fin k → ℝ)))
  refine ⟨orth,?_,?_⟩
  · let f := Q.toLinearMap.comp (range A).subtype
    have sub : range f ≤ (range B).dualAnnihilator := by
      rintro _ ⟨⟨_,v,rfl⟩,rfl⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨u,rfl⟩
      exact orth A ha v u
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (Q.injective h)
    have le := Submodule.finrank_mono sub
    rw [finrank_range_of_inj inj] at le
    have sz := Subspace.finrank_add_finrank_dualAnnihilator_eq (range B)
    rw [two_mul, r]
    exact (Nat.add_le_add_left (r.symm.le.trans le) _).trans sz.le
  · intro rr
    exact galeMergeClaim C H a.1 A J B Q rel sp ha ann (by omega) a.2.1

end F23
